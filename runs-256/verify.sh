#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B check.py
(
  cd lean
  lean --version
  lean -j2 Runs.lean | diff -u axioms.txt -
  cat axioms.txt
  lean -j2 Cuts.lean | diff -u cuts-axioms.txt -
  cat cuts-axioms.txt
)
echo "Files, arithmetic and conditional Lean deductions verified. Numerical replay is separate."
