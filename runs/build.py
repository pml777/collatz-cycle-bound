"""Build the note with pdfLaTeX and BibTeX in a clean directory."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent


def build(work):
    for name in ("runs.tex", "refs.bib"):
        shutil.copyfile(root / name, work / name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798329600", FORCE_SOURCE_DATE="1", TZ="UTC")
    latex = ["pdflatex", "-no-shell-escape", "-halt-on-error",
             "-interaction=nonstopmode", "runs.tex"]
    for cmd in (latex, ["bibtex", "runs"], latex, latex):
        subprocess.run(cmd, check=True, cwd=work, env=env)
    log = (work / "runs.log").read_text(errors="replace")
    if any(warning in log for warning in ("undefined references", "undefined citations",
                                           "Rerun to get cross-references right")):
        raise RuntimeError("Unresolved references in the final pass")
    shutil.copyfile(work / "runs.pdf", root / "runs.pdf")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        build(Path(directory))
