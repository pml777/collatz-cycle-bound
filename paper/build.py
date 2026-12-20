"""Build the PDF and the two-file source archive in a clean directory."""
import gzip
from io import BytesIO
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

paper = Path(__file__).resolve().parent
archive = paper.parent / "arxiv" / "grid_bound.tar.gz"


def build(work):
    for name in ("grid_bound.tex", "refs.bib"):
        shutil.copyfile(paper / name, work / name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797638400", FORCE_SOURCE_DATE="1", TZ="UTC")
    latex = ["pdflatex", "-no-shell-escape", "-halt-on-error",
             "-interaction=nonstopmode", "grid_bound.tex"]
    for cmd in (latex, ["bibtex", "grid_bound"], latex, latex):
        subprocess.run(cmd, check=True, cwd=work, env=env)

    with BytesIO() as raw:
        with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name in ("grid_bound.tex", "grid_bound.bbl"):
                data = (work / name).read_bytes()
                info = tarfile.TarInfo(name)
                info.size = len(data)
                tar.addfile(info, BytesIO(data))
        package = gzip.compress(raw.getvalue(), compresslevel=9, mtime=0)
    shutil.copyfile(work / "grid_bound.pdf", paper / "grid_bound.pdf")
    archive.parent.mkdir(exist_ok=True)
    archive.write_bytes(package)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        build(Path(directory))
