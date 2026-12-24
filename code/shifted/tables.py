"""Recompute all lookup tables in the shifted rotating-cut sweep.

Give the path to the local C++ sweep source. Its table initialization is
compiled and read here. The expected entries use direct integer iteration.
The variable stopping principle is due to S. R. Bonam.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import tempfile

U = 1 << 54
# Read the program's tables without the command-line driver.
DUMP = r"""
int main() {
    prepare();
    for (unsigned i=0; i!=81*256; ++i) std::cout << unsigned(flags[i]) << '\n';
    for (unsigned i=0; i!=65536; ++i)
        std::cout << exact[i] << ' ' << top[i] << '\n';
    for (unsigned i=0; i!=2048; ++i) {
        auto const &a=lists[i];
        check(a.n<=11);
        std::cout << a.n;
        for (unsigned j=0; j<a.n; ++j) std::cout << ' ' << unsigned(a.level[j]);
        std::cout << '\n';
    }
    for (unsigned i=0; i!=4096; ++i)
        std::cout << tab[i].p << ' ' << tab[i].y << '\n';
}
"""


def fail_unless(ok, what):
    if not ok:
        raise ValueError(what)


def trajectory(x, horizon):
    factor = 1
    for s in range(1, horizon + 1):
        if x & 1:
            factor *= 3
            x = 3*x + 1
        x //= 2
        yield s, x, factor


def group(i):
    # The coarse fraction is the left endpoint of the cell. The quotient
    # reduced modulo 256 fixes all parities needed for the eight steps.
    ans = 0
    for k in range(5):
        d = 3**(4-k)
        x = i // d + 2
        if x % 2 == 0 or (k and x % 3 == 0):
            continue
        if all((y-2)*(1 << s)*d > p*i for s, y, p in trajectory(x, 8)):
            ans |= 1 << k
    return ans


def exact(x):
    # At stop s the comparison is
    # 2^s U (y-2) <= 3^c (U(x-2)+f). Find the least f at which any
    # prefix stops, using signed differences on the small representative.
    stops = []
    for s, y, p in trajectory(x, 16):
        value = (1 << s)*U*(y-2)
        stops.append(-((-value)//p) - U*(x-2))
    t = min(U, max(0, min(stops)))
    v = min(65535, t // (1 << 38))
    for f in {0, U-1, t-1, t}:
        if not 0 <= f < U:
            continue
        keep = (f >> 38) < v or ((f >> 38) == v and f < t)
        expected = all((y-2)*(1 << s)*U > p*(U*(x-2)+f)
                       for s, y, p in trajectory(x, 16))
        fail_unless(expected == keep, ("threshold boundary", x, f))
    return t, v


def last(x):
    *_, (_, y, _) = trajectory(x, 12)
    return y


def compare(dump):
    data = iter(dump.splitlines())

    def row(family, key, *want):
        got = next(data, None)
        fail_unless(got == b" ".join(str(a).encode("ascii") for a in want),
                    (family, key, got, want))

    for i in range(81*256):
        row("eight-step table", i, group(i))
    for x in range(65536):
        row("sixteen-step table", x, *exact(x))
    for b in range(2048):
        levels = [k for k in range(11) if b & (1 << k)]
        row("level list", b, len(levels), *levels)
    for a in range(4096):
        lo = last(a)
        row("jump", a, last(a + 4096) - lo, lo)
    fail_unless(next(data, None) is None, "additional table rows")


def run(path):
    source = path.read_text()
    fail_unless(source.count("int main(") == 1, "sweep entry point")
    with tempfile.TemporaryDirectory() as d:
        src, exe = Path(d)/"tables.cpp", Path(d)/"tables"
        src.write_text(source.partition("int main(")[0] + DUMP)
        subprocess.run(["g++", "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
                        str(src), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        dump = subprocess.check_output([str(exe)])
    compare(dump)
    print("PASS 20736 grouped masks, 65536 integer thresholds and top words,",
          "2048 level lists, 4096 affine jumps")
    print("table dump SHA256", sha256(dump).hexdigest())
    # Executable negative control. Flip the first mask in the dumped data.
    try:
        compare(str(int(dump.splitlines()[0]) ^ 1).encode() + b"\n" + dump.partition(b"\n")[2])
    except ValueError as err:
        fail_unless(err.args[0][0:2] == ("eight-step table", 0), "negative control")
    else:
        raise ValueError("altered mask passed")
    print("PASS altered first mask rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    run(parser.parse_args().sweep)
