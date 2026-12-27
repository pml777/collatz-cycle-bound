#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# == 0 ]]; then
    exec python3 -B - <<'PY'
import subprocess
import tempfile
with tempfile.TemporaryDirectory() as work:
    subprocess.run(["bash", "replay.sh", work], check=True)
PY
fi
source_dir=$PWD
work=$1
mkdir "$work/independent"
cp ./*.cpp ./*.py ./*.in "$work/independent/"
ln -s "$source_dir/../code" "$work/code"
cd "$work/independent"
echo "Checking 158 earlier rows with the second implementation"
g++ -std=c++17 -O3 open_grid.cpp -lgmpxx -lgmp -o grid-test
./grid-test < grid.in > grid.out
cmp grid.out "$source_dir/grid.out"
python3 -B independent.py full > arithmetic.log
python3 -B auxiliary.py
echo "Checking 99 additional rows"
g++ -std=c++17 -O3 split_lists.cpp -lgmpxx -lgmp -o split-test
./split-test < split.in > split.out
cmp split.out "$source_dir/split.out"
python3 -B split_bounds.py > split.txt
cmp split.txt "$source_dir/../code/Q298_SPLIT_XF3.txt"
echo "Independent numerical replay passed, including all 229 lines of the final transcript."
