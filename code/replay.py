#!/usr/bin/env python3
"""Check all endpoints, witness totals by level, time and input sums.
The two arithmetic implementations have different output formats.
No table of expected hits or interior values is given to either one.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

import verify

import anchors as old

SOURCE = "d8b21bb9407c3c13badf9a89120a3bff7fc42aac06c8036f61971fd3eb24bc68"
require = old.require
must_fail = old.must_fail
MASK = (1 << 64)-1


def read_check(lines):
    head = (rf"open check D=71 span={old.SPAN} pieces={old.TOTAL} "
            r"start=(\d+) stop=(\d+) workers=[1-6] masks=65536 jumps=4096")
    m = lines and re.fullmatch(head, lines[0])
    require(m, "second header")
    a,b = map(int, m.groups())
    require(0 <= a < b <= old.TOTAL, "second range")
    require(re.fullmatch(rf"close check start={a} stop={b} wall=\d+\.\d+", lines[-1]),
            "second trailer")
    found = {}
    for rec in lines[1:-1]:
        fields = rec.split()
        require(len(fields) == 16 and fields[0] == "piece", "second record")
        require(all(s.isdigit() for s in fields[1:8]+fields[9:]), "second data")
        p, first, c, after, steps, last, large = map(int, fields[1:8])
        require(a <= p < b and p not in found, ("second id", p))
        require((first, after) == (old.anchor(p), old.anchor(p+1)), ("second anchors", p))
        require(0 < c <= after, ("second reach", p))
        require(re.fullmatch(r"[a-f0-9]{16}", fields[8]), ("second checksum format", p))
        counts = tuple(map(int, fields[9:]))
        require(max(counts) <= old.SPAN, ("second level", p))
        require(last <= 65536 and large <= sum(counts), ("second deadline", p))
        require(max(sum(counts),last) <= steps <= sum(counts)*last, ("second time", p))
        if not large:
            require(steps%12 == last%12 == 0 and steps >= 12*sum(counts), ("second jumps", p))
        found[p] = (after-c, counts, steps, last, large, int(fields[8], 16))
    require(len(found) == b-a, "missing second piece")
    return found


def independent(rec):
    line, slack, counts, ticks, latest, large = rec
    # The first run accumulated x+t, the second run accumulated x alone.
    return (slack, counts, ticks, latest, large,
            (int(line.split()[-1], 16) - ticks) & MASK)


def compare(first, second):
    require(first.keys() == second.keys(), "different ranges")
    for p, rec in second.items():
        expected = independent(first[p])
        require(rec == expected, ("record disagreement",p,expected,rec))


def controls(lines, first):
    actual = read_check(lines)
    p = int(lines[1].split()[1])
    target = {p: first[p]}
    v = actual[p]
    compare(target, {p:v})
    def change(n, replacement):
        row = lines[1].split()
        row[n] = replacement
        return lines[:1] + [" ".join(row)] + lines[2:]
    must_fail(lambda: read_check(lines[:-1]), "second trailer")
    must_fail(lambda: read_check(lines[:1]+lines[2:]), "missing second piece")
    must_fail(lambda: read_check(lines[:2]+lines[1:]), "second id")
    must_fail(lambda: read_check(change(2,str(old.anchor(p)+1))), "second anchors")
    must_fail(lambda: read_check(change(3,str(old.anchor(p+1)+1))), "second reach")
    must_fail(lambda: read_check(change(6,"65537")), "second deadline")
    must_fail(lambda: compare(target, {}), "different ranges")
    for j in range(len(v)):
        w = list(v)
        if j == 1:
            w[j] = tuple([w[j][0]+1]+list(w[j][1:]))
        else:
            w[j] ^= 1
        must_fail(lambda: compare(target, {p:tuple(w)}), "record disagreement")


def read_group(files, loader, prefix):
    batches = []
    first_lines = None
    for file in files:
        buf = file.read_bytes()
        require(buf.endswith(b"\n"), (file, "unfinished line"))
        lines = buf.decode("ascii").splitlines()
        data = loader(lines)
        if first_lines is None:
            first_lines = lines
        print(file.name, min(data), max(data)+1, sha256(buf).hexdigest())
        batches.append(data)
    return old.coverage(batches, prefix), first_lines


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--first", nargs="+", type=Path)
    parser.add_argument("--second", nargs="+", type=Path)
    parser.add_argument("--prefix", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent / "certificates"
    if bool(args.first) != bool(args.second):
        parser.error("supply both --first and --second or neither")
    if not args.first:
        args.first = sorted(root.glob("forward_*.txt"))
        args.second = sorted(root.glob("check_*.txt"))
    verify.arithmetic()
    for i in range(3):
        verify.audit(i, root / f"row{i}.txt")
    for name, digest in (("forward_check.c",SOURCE), ("forward.cpp",old.SOURCE)):
        actual = sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
        require(digest == actual, ("changed source",name))
        print(name,digest)
    a,one = read_group(args.first,old.parse,args.prefix)
    b,two = read_group(args.second,read_check,args.prefix)
    old.controls(one)
    controls(two,a)
    compare(a,b)
    print("first reader 8 negative controls, second and joint 13, all rejected")
    print("compared pieces",len(a),"out of",old.TOTAL,"emitted positions",len(a)*old.SPAN)
    keys = sorted(b)
    rows = [b[i] for i in keys]
    print("low and high ids",keys[0],keys[-1])
    print("least spare and its piece",min((b[i][0],i) for i in keys))
    print("totals at levels 0 to 6", *(sum(r[1][l] for r in rows) for l in range(7)))
    print("witnesses",sum(sum(r[1]) for r in rows),"calls",sum(r[2] for r in rows),
          "latest",max(r[3] for r in rows),"fallbacks",sum(r[4] for r in rows))
    print("first chronological S records",
          sha256("".join(a[i][0]+"\n" for i in keys).encode("ascii")).hexdigest())
    digest = sha256("".join(f"{i} {b[i]}\n" for i in keys).encode("ascii")).hexdigest()
    print("both normalized", digest)
    if not args.prefix:
        require(digest == "68b16adb28fd604a637a5e970268a7830de08b697d3046e1041d5a772e86c402",
                "forward digest")
        print("combined bound", old.A, "odd,", old.N, "shortcut,", old.A+old.N, "ordinary")
    print("PREFIX ONLY" if args.prefix else "FULL PIECE AGREEMENT")
    print("Native evidence. Agreement of piece summaries does not prove execution.")


if __name__ == "__main__":
    main()
