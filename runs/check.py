"""Rebuild both transcripts and tie the printed and formal data to the replay."""
from pathlib import Path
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
        for name in ("Q298_RUN_BOUND_XF3", "Q298_ENDINGS_XF3", "certificate"):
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
                   (dest/"Q298_ENDINGS_XF3.txt").read_text(),
                   (root/"lean"/"Runs.lean").read_text(),
                   (root/"runs211.typ").read_text())


def crosscheck(cert, log, lean, note):
    lines = cert.splitlines()
    for line in lines[:4]:
        name, value = line.split()
        assert f"def {name} : Nat := {value}" in lean.splitlines()
    tables = cert[cert.index("def caps80"):].rstrip()
    assert tables in lean
    cuts = [line.split()[5:] for line in lines if line.startswith("cut ")]
    rows = [line.split()[6:] for line in lines if line.startswith("b marks ")]
    bands = [line.split() for line in log.splitlines() if line.startswith("BAND ")]
    assert len(cuts) == 6 and len(rows) == len(bands) == 5
    for i, data in enumerate(cuts):
        assert f"def w{i} : Pair := ⟨{', '.join(data)}⟩" in lean.splitlines()
    for i, (row, band) in enumerate(zip(rows, bands), 1):
        b, m, base, slope, cap, margin = row
        start = cuts[i-1][0]
        assert [start, b, m, cap, margin] == [band[4], band[7], band[9], band[-3], band[-1]]
        assert f"def r{i} : Band := ⟨w{i-1}.cut, w{i}, {b}, {m}, {base}, {slope}⟩" in lean.splitlines()
        match = re.search(rf"(?m)^\s*\[{int(start):,}\], \[([^]]+)\], \[{b}\], \[{m}\], \[{int(cap):,}\],", note)
        assert match, f"Band {i} missing from paper"
        from fractions import Fraction
        lower = Fraction(1, 10**27) if match[1] == "$10^(-27)$" else Fraction(match[1])
        assert lower < Fraction(band[13].lstrip("[").split(",")[0])
    assert f"{min(int(x[-1]) for x in rows):,}" in note
    print("Matched the logarithm bounds, six pairs, 418 arc bounds and five bands")


if __name__ == "__main__":
    replay()
