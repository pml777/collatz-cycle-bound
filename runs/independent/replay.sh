#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R ../code "$work/code"
cd "$work/code/checks/Q303_U4"
python3 -B endpoint.py >endpoint.log
cmp "$here/endpoint.txt" endpoint.log
echo 'Independent arithmetic reproduced.'
g++ -std=c++17 -O3 -Wall -Wextra -pthread word_replay.cpp -lgmpxx -lgmp -o "$work/words"
MALLOC_ARENA_MAX=4 "$work/words" ../../Q303_CEILING_XF3.cert ../../Q303_CEILING_XF3.rows ../../Q303_CEILING_XF3.parts >word_replay.log
cmp "$here/word_replay.txt" word_replay.log
python3 -B compare.py >compare.log
cmp "$here/compare.txt" compare.log
cat compare.log
echo 'Independent arithmetic and all 80 rows passed.'
