"""Recompute the arithmetic and compare the files used by the paper and Lean."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
code = root / 'code'
if not __debug__:
    raise RuntimeError("Enable Python assertions")


def regenerate(script, saved, *args):
    data = subprocess.check_output([sys.executable, "-B", script, *args], cwd=code)
    if data != (code / saved).read_bytes():
        raise ValueError(f"{saved} differs from regenerated output")
    print("Matched", saved)
    return data.decode()


def crosscheck(cert, log, lean, note):
    lines = cert.splitlines()
    assert r"\newcommand{\runfloor}{229}" in note
    assert "def runFloor : Nat := 229" in lean
    assert "2^(511-b)" in lean and 'theorem run_bound' in lean
    assert lines[4] == "Applicable rows for one and two constant descents 80 37"
    for line in lines[:4]:
        key, value = line.split()
        assert f"def {key} : Nat := {value}" in lean.splitlines()
    tables = cert[cert.index("def caps81"):].rstrip()
    assert tables in lean
    for b in (81,200):
        values = tables.split(f"def caps{b} : List Nat := [")[1].split(']')[0]
        caps = list(map(int,values.split(',')))
        assert len(caps) == 227 and caps == sorted(caps)
    cuts = [line.split()[5:] for line in lines if line.startswith("cut ")]
    rows = [line.split()[6:] for line in lines if line.startswith("b marks ")]
    bands = [line.split() for line in log.splitlines() if line.startswith("BAND 228 ")]
    following = [line.split() for line in log.splitlines() if line.startswith("BAND 229 ")]
    assert len(cuts) == 6 and len(rows) == len(bands) == len(following) == 5
    L,U,L3,U3 = [int(x.split()[1]) for x in lines[:4]]
    for i, data in enumerate(cuts):
        assert f"def w{i} : Pair := ⟨{', '.join(data)}⟩" in lean.splitlines()
    for i, (row, band, nxt) in enumerate(zip(rows, bands, following), 1):
        b,m,base,slope,cap,margin = row
        start = cuts[i-1][0]
        assert [str(i),start,b,m,cap,margin] == [band[j] for j in (2,4,6,8,12,14)]
        assert band[2:12] == nxt[2:12]
        assert int(nxt[12])+int(nxt[14]) == int(start)
        assert (int(nxt[14]) < 0) == (i == 4)
        assert int(margin) == int(start)-int(cap) > 0
        assert f"def r{i} : Band := ⟨w{i-1}.cut, w{i}, {b}, {m}, {base}, {slope}⟩" in lean.splitlines()
        match = re.search(rf"(?m)^{int(start):,} & ([^&\n]+) & {b} & {m} & {int(cap):,}\\\\$",note)
        assert match, f"Band {i} missing from paper"
        a,d = map(int,cuts[i][-2:])
        lo,hi = Fraction(a*L-d*U3,2**441),Fraction(a*U-d*L3,2**441)
        scale = 10**6 if i < 5 else 10**27
        digits = int(lo*scale)
        assert digits == int(hi*scale)
        if i < 5:
            assert match[1] == f"{digits//scale}.{digits%scale:06d}"
        else:
            assert digits == 1 and match[1] == r"\(10^{-27}\)"
        fee = 2*(int(m)-1)+Fraction(2*(115-int(m)),2**(int(b)-70))
        assert Fraction(band[10]) == fee < Fraction(digits,scale) <= lo
    shortfall = min(int(x[-1]) for x in rows)
    assert f"{shortfall:,}" in note
    assert f"theorem margin : r4.start - r4.capacity = {shortfall} " in lean
    print("Matched six pairs, 454 arc bounds, five strict margins and both budgets")
    pair = next(x for x in log.splitlines() if x.startswith('ONLY PAIR ')).split()
    k,t,two,three = [int(pair[j]) for j in (2,3,5,7)]
    nxt = int(following[3][12])
    assert gcd(k,t)==1 and max(two,three)<k==int(cuts[3][0])<nxt<2*k
    digits = note.replace(r"\,", "")
    assert all(str(n) in digits for n in (k,t,nxt,two,three))
    lo,hi = t*L-k*U3,t*U-k*L3
    assert 210163140723*2**441 < lo*10**12 < hi*10**12 < 210163140724*2**441
    assert 2*k*hi < L and k*(4096+226)*2**441 < 2048*L
    fee = 2**71*(Fraction(2,2**75)+Fraction(2,2**82)+Fraction(224,2**85))
    assert fee == Fraction(143,1024) < Fraction(lo,2**441)
    assert '143/1024' in note and str(k+1) in digits
    lows = [r.split() for r in log.splitlines() if r.startswith("LOWER ")]
    assert len(lows)==2 and lows[0][4]=='96' and lows[1][2]=='5479170'
    for row in lows:
        bound = int(row[12])
        assert bound-k == int(row[-1]) > 0 and f"{bound:,}" in note
    assert '5479170' in digits and 'longer than 96' in note
    residues = [r.split() for r in log.splitlines() if r.startswith("RESIDUE ")]
    assert len(residues)==6
    for row in residues:
        assert ' & '.join(row[1:6]+row[7:]) in note
    print("Matched the remaining count pair, six obstruction rows and both lower estimates")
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
    assert [n-229 for n in (522,229,212,2*305)] == [293,0,-17,381]
    assert round(Fraction(3,7)*2**71*Fraction(89012,10**27),7) == Fraction(900744,10**7)
    assert '0.0900744' in note
    print("Checked the two open paths and the separate substitution after (57)")


if __name__ == "__main__":
    log = regenerate("Q303_CEILING_XF3.py","Q303_CEILING_XF3.txt","--arithmetic")
    cert = regenerate("certificate.py","certificate.txt")
    crosscheck(cert,log,(root/"lean/Runs.lean").read_text(),(root/"runs.tex").read_text())
    print("Arithmetic checked. Run both replay scripts to verify the numerical exclusions.")
