#!/usr/bin/env python3
"""Check the forward anchors, projection, endpoints and piece records.
No execution of interior steps. A prefix is accepted only with --prefix.
"""
from functools import cache
from math import comb
import re

Q, H = 2605281674813, 1643749725074
P, J = 1193652440098, 753110839881
N, A = Q + P, H + J
D, W, C = 2**71, 2**52, 2**240
F, U, R = 4*D*W, 2**15, 10**27
SPAN, L = 2**28, 2**41
TOTAL = L // SPAN
SEED = 1766847064779129385258593127786162938468751752412763220316174582181123168
SOURCE = "d4e57b930ecacc8da0eebb8e185b536b7e3295e249a0a84f6ec1bc826f4afca0"


def require(ok, where):
    if not ok:
        raise ValueError(where)


@cache
def power(i):
    if not i:
        return SEED
    return power(i-1)**2 // C


def printed(j):
    require(0 <= j < Q, "old position")
    v = j % 8192
    acc = C
    # The published rule rounds each selected product in increasing bit order.
    z = j-v
    while z:
        acc = acc * power((z & -z).bit_length()-1) // C
        z &= z-1
    out = 0
    for r in range(4):
        out += (F*acc//C) * comb(v, r)
        acc = acc * (SEED-C) // C
    require(F <= out < 3*F, "old cut band")
    return out


def projection(i):
    return Q * ((-i*A) % N) // N


@cache
def anchor(p):
    require(0 <= p <= TOTAL, "piece index")
    i = p*SPAN
    j = (-i*H) % Q
    require((i == 0 and j == 0) or j == 1+projection(i), ("angle", p))
    out = printed(j) * U * (R-194*i) // (4*W*R)
    require(0 < out < 3*D*U, ("anchor band", p))
    return out


def header():
    require(Q*A-N*H == N*J-P*A == 1, "determinants")
    require(anchor(0) == D*U and projection(N) == 0, "return")
    spare = U*printed(projection(L)) - 4*W*anchor(TOTAL) - W*U
    require(spare >= 0 and 5*3**8 >= U, "coordinate change")
    return (f"ARC q={Q} h={H} L={L} U={U} m=5 K=7 span={SPAN} "
            f"jL={(-L*H) % Q} gap={spare}")


def wide(s):
    require(re.fullmatch(r"[a-f0-9]{1,16}:[a-f0-9]{16}", s), "wide field")
    return int(s.replace(":", ""), 16)


def parse(lines):
    require(len(lines) >= 4 and lines[0] == header(), "header")
    m = re.fullmatch(r"begin pieces=\[([0-9]+),([0-9]+)\) length=([0-9]+) threads=([1-8])", lines[1])
    require(m, "start")
    first, end, size, threads = map(int, m.groups())
    require(0 <= first < end <= TOTAL and size == SPAN, "extent")
    tail = f"done pieces=[{first},{end}) length={SPAN} wall="
    require(lines[-1].startswith(tail) and re.fullmatch(r"\d+\.\d+", lines[-1][len(tail):]), "finish")
    rows = {}
    for line in lines[2:-1]:
        fields = line.split()
        require(len(fields) == 18 and fields[0] == "S", "format")
        p, lo, hi = map(int, fields[1:4])
        require(first <= p < end and p not in rows, ("piece id", p))
        require((lo, hi) == (SPAN*p, SPAN*(p+1)), ("range", p))
        start, reached, nxt = map(wide, fields[4:7])
        require(start == anchor(p) and nxt == anchor(p+1), ("anchors", p))
        require(0 < reached <= nxt, ("seam", p))
        counts = tuple(map(int, fields[7:14]))
        mass, latest, fallback = map(int, fields[14:17])
        require(all(0 <= y <= size for y in counts), ("counts", p))
        count = sum(counts)
        require(0 <= latest <= 65536 and 0 <= fallback <= count, ("deadline", p))
        require(max(latest, count) <= mass <= count*latest, ("calls", p))
        if not fallback:
            require(mass % 12 == latest % 12 == 0 and 12*count <= mass, ("jumps", p))
        require(re.fullmatch(r"[a-f0-9]{16}", fields[-1]), ("checksum format", p))
        rows[p] = (line, nxt-reached, counts, mass, latest, fallback)
    require(len(rows) == end-first, "missing piece")
    return rows


def coverage(batches, prefix):
    rows = {}
    for batch in batches:
        require(not rows.keys() & batch.keys(), "overlap")
        rows.update(batch)
    require(rows and min(rows) == 0 and max(rows) == len(rows)-1, "gap")
    require(len(rows) == TOTAL or prefix, "incomplete run")
    return rows


def must_fail(f, reason):
    try:
        f()
    except ValueError as exc:
        require(str(exc) == reason or (isinstance(exc.args[0], tuple)
                and exc.args[0][0] == reason), ("wrong failure", reason, exc))
    else:
        raise ValueError(("false pass", reason))


def controls(lines):
    batch = parse(lines)
    sample = lines[2].split()
    def change(n, replacement):
        row = sample.copy()
        row[n] = replacement
        return lines[:2] + [" ".join(row)] + lines[3:]
    def fmt(x):
        return f"{x>>64:x}:{x%(1<<64):016x}"
    must_fail(lambda: parse(change(4, fmt(wide(sample[4])+1))), "anchors")
    must_fail(lambda: parse(change(5, fmt(wide(sample[6])+1))), "seam")
    must_fail(lambda: parse(change(15, "65537")), "deadline")
    must_fail(lambda: parse(lines[:-1] + [lines[2], lines[-1]]), "piece id")
    must_fail(lambda: parse(lines[:-1] + [""]), "finish")
    must_fail(lambda: coverage([batch, batch], False), "overlap")
    must_fail(lambda: coverage([{0: None}], False), "incomplete run")
    must_fail(lambda: coverage([{0: None, 2: None}], True), "gap")
