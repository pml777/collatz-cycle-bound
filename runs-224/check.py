"""Rebuild all transcripts and tie the printed and formal data to the replay."""
from pathlib import Path
from fractions import Fraction
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
code = root / "code"


def replay():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Enable Python assertions")
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for src in [*code.glob("*.py"), *code.glob("*.cpp")]:
            shutil.copyfile(src, dest / src.name)
        for name in ("Q298_RUN_BOUND_XF3", "Q298_ENDINGS_XF3", "Q298_BLOCKS_XF3", "Q298_SPLIT_XF3", "certificate"):
            print(f"Rebuilding {name}", flush=True)
            out = dest / (name + ".txt")
            with out.open("wb") as stream:
                subprocess.run([sys.executable, "-B", "-u", name + ".py"],
                               cwd=dest, stdout=stream, check=True)
            actual = out.read_bytes()
            if actual != (code / out.name).read_bytes():
                raise RuntimeError(f"Transcript mismatch in {out.name}")
            print(f"Matched {len(actual.splitlines())} lines", flush=True)
        crosscheck((dest/"certificate.txt").read_text(),
                   (dest/"Q298_SPLIT_XF3.txt").read_text(),
                   (root/"lean"/"Runs.lean").read_text(),
                   (root/"runs.tex").read_text())


def crosscheck(cert, log, lean, note):
    lines = cert.splitlines()
    assert r"\newcommand{\runfloor}{224}" in note and "def runFloor : Nat := 224" in lean
    assert lines[4] == "Unit rows for one and two constant descents 160 58"
    for line in lines[:4]:
        name, value = line.split()
        assert f"def {name} : Nat := {value}" in lean.splitlines()
    tables = cert[cert.index("def caps80"):].rstrip()
    assert tables in lean
    cuts = [line.split()[5:] for line in lines if line.startswith("cut ")]
    rows = [line.split()[6:] for line in lines if line.startswith("b marks ")]
    bands = [line.split() for line in log.splitlines() if line.startswith("BAND ")]
    assert len(cuts) == 6 and len(rows) == len(bands) == 5
    L,U,L3,U3 = [int(x.split()[1]) for x in lines[:4]]
    for i, data in enumerate(cuts):
        assert f"def w{i} : Pair := ⟨{', '.join(data)}⟩" in lean.splitlines()
    for i, (row, band) in enumerate(zip(rows, bands), 1):
        b, m, base, slope, cap, margin = row
        start = cuts[i-1][0]
        assert [start, b, m, cap, margin] == [band[4], band[7], band[9], band[-3], band[-1]]
        assert f"def r{i} : Band := ⟨w{i-1}.cut, w{i}, {b}, {m}, {base}, {slope}⟩" in lean.splitlines()
        match = re.search(rf"(?m)^{int(start):,} & ([^&\n]+) & {b} & {m} & {int(cap):,}\\\\$", note)
        assert match, f"Band {i} missing from paper"
        # The upper neighbour for this interval gives an enclosure for Fg.
        a, d = map(int, cuts[i][-2:])
        lo = Fraction(a*L-d*U3, 2**377)
        hi = Fraction(a*U-d*L3, 2**377)
        small, large = map(Fraction, band[13].strip("[]").split(","))
        assert small < lo <= hi < large
        scale = 10**6 if i < 5 else 10**27
        digits = (lo*scale) // 1
        assert digits == (hi*scale) // 1
        if i < 5:
            assert match[1] == f"{digits//scale}.{digits%scale:06d}"
        else:
            assert digits == 1 and match[1] == r"\(10^{-27}\)"
        assert Fraction(band[-5]) < Fraction(digits, scale) < small
        if i == 4:
            left, right = band[13].strip("[]").split(",")
            assert f"{left}<Fg_*<{right}" in note
    assert f"{min(int(x[-1]) for x in rows):,}" in note
    k, t = map(int, bands[3][4:6])
    assert f"NEXT determinant zero, only remaining pair {k} {t} " in log
    next_cap = int(re.search(r"NEXT 224 first b forcing a mark 81 cap (\d+)", log)[1])
    two = int(re.search(r"NEXT cap at 2 marks b=81 (\d+)", log)[1])
    assert two < k <= next_cap < 2*k
    digits = note.replace(r"\,", "")
    assert all(str(n) in digits for n in (k,t,next_cap,two))
    from math import gcd
    assert gcd(k,t) == 1
    lo, hi = t*L-k*U3, t*U-k*L3
    assert 210163140723*2**377 < lo*10**12 < hi*10**12 < 210163140724*2**377
    assert 90065*7*2**377 < 3*lo*10**6 < 3*hi*10**6 < 90075*7*2**377
    assert next_cap*hi < L and k*(4096+222)*2**377 < 2048*L
    # Section 5.3. The lower estimate is for the table, not a length
    # that an actual path is required to attain.
    single = int(re.search(r"one-arc lower bound for all b>=70 (\d+)", log)[1])
    three = int(re.search(r"at 3 marks b=97 (\d+)", log)[1])
    assert single > 249*10**18 > k > three
    assert str(three) in digits and f"k_*+1={k+1}" in digits
    assert "2^{75}" in note
    price = (Fraction(2, 2**75) + Fraction(2, 2**82) + Fraction(220, 2**98)) * 2**71
    assert price < Fraction(126,1000) < Fraction(lo,2**377)
    # Two open paths used in the literature comparison in section 6.
    def path(x, exponents):
        labels = [x]
        for a in exponents:
            x, rem = divmod(3*x+1, 2**a)
            assert rem == 0 and x % 2 == 1
            labels.append(x)
        return labels
    s = 2**67
    x = path(27+32*s, [1,2,1,1,1,1])
    assert x[1:3] == [41+48*s, 31+36*s] and x[2] % 64 == 31
    assert (3*x[-1]+1) % 4 == 0
    x = path(2**74-5, [1,2,1,2])
    assert x[2] == 9*2**71-5 and x[4]+1 == 81*2**68-4 > 36*2**68
    assert all(z > 2**71 for z in x)
    assert [n-224 for n in (522,229,212,2*305)] == [298,5,-12,386]
    print("Matched the logarithm bounds, six pairs, 666 arc bounds and five bands")
    print("Checked the remaining count pair at 224 and the two open paths")


if __name__ == "__main__":
    replay()
