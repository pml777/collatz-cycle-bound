#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B check.py
cd lean
lean --version
lean -j2 Runs.lean | diff -u axioms.txt -
cat axioms.txt
echo 'All computations and Lean checks passed.'
