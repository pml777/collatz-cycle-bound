# Reproducing the finite tests

## Row 8

Run these commands from the **code** directory. Python 3.9 or later
suffices for the transcript replay. The native programs require a C++20
compiler with unsigned 128-bit integers and the GMP and GMP C++ libraries.

```sh
python3 -B shifted/replay.py
```

[The ordered transcript](certificates/row8.txt) has one line per chunk.
Each begins with `chunk` followed by twenty decimal integers.

| Fields | Meaning |
|---|---|
| 1–2 | Left endpoint, right endpoint excluded |
| 3 | Addresses sent by the grouped filter |
| 4 | Descent requests after the exact test |
| 5–15 | Requests by level 0 through 10 |
| 16–18 | Total shortcut steps in descents, latest successful inspection, paths switched to arbitrary precision |
| 19–20 | Sums of tested inputs and successful endpoints, each modulo 2⁶⁴ |

The replay verifies the margin calculations, coverage of all 68,325 chunks,
the counts and bounds, equality with five separately recomputed records,
and the SHA-256 digest in [totals.json](shifted/totals.json). It also
rejects ten altered records and an incomplete transcript. The deadline is
65,536 shortcut steps. The latest inspection can occur after the first
drop. The transcript alone cannot show that every orbit was evaluated.

### Recompute the tables and sample chunks

```sh
python3 -B shifted/tables.py shifted/scan.cpp
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror shifted/scan.cpp -lgmpxx -lgmp -o scan8
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror shifted/independent.cpp -lgmpxx -lgmp -o independent8
python3 -B shifted/scalar.py ./scan8
./independent8 shifted/samples.txt
./independent8 shifted/samples.txt --first-large
```

The table check uses single steps for each of the 20,736 group entries,
65,536 thresholds, 2,048 lists and 4,096 affine jumps. It rejects a
deliberately changed mask. The scalar check compares detailed tuples
at four short intervals of row 8. The sample file lists the records for
indices 0, 68,324, 22,775, 34,162 and 385 in that order. The independent
reader evaluates all eleven levels directly and inspects descents with
two six-step jumps. The second invocation checks the first chunk needing
a large-integer path. Neither sample is a second complete scan.

### Repeat the full native calculation

Use a fresh output path and choose the number of workers to suit local
resources. The example uses four. This is a large computation.

```sh
python3 -B shifted/regenerate.py ./scan8 row8-new.txt --workers 4
python3 -B shifted/replay.py row8-new.txt
```

The driver invokes `scan8 8 START END count` on intervals of 2²⁸ positions,
except for the final shorter interval. Each start must be divisible by 8,192.
For a small check, `./scan8 8 0 8192 detail` prints position, level,
starting integer, inspection time and endpoint for every retained input,
followed by the chunk summary. Using 8 as the first argument selects the
published grid. The separate parameter 2 exercises the shifted code at the
earlier spacing. The original row 2 calculation below uses a different cut.

The grouped reader uses the shifted coordinate described in Section 6,
following [S. R. Bonam's variable cut, v1.1.0](https://doi.org/10.5281/zenodo.25577054).
The numerator for every starting integer uses the full fractional product.
The Lean statement `Collatz.Composite.RowEight.bound` takes the finite
descent implication in [Shifted.lean](../lean/Shifted.lean) and convergence
below 2⁷¹ as its external inputs.

## Earlier grids and the joined list

### Replay the earlier results

From this directory, with Python 3.9 or later, run

```sh
python3 -B controls.py
python3 -B replay.py
```

The second command checks the three [grid transcripts](certificates/),
the rational comparisons and the two independent forward calculations.
It recalculates the piece anchors by integer arithmetic, checks coverage
and all endpoint inequalities, compares both sets of records and checks
the normalized digest. The readers also reject 21 deliberately damaged
inputs or comparisons. A successful replay ends with
`FULL PIECE AGREEMENT`. These transcripts are summaries. To recompute
all interior steps and descents, run the native programs below.

## Recompute the forward part of the joined list

Use 64-bit Linux, GCC with 128-bit integer types, OpenMP and GMP including
its C++ headers. Both programs generate all inputs internally. The first
uses the row 2 rotation and advances the state directly. The second uses
the longer period, constructs the selection table by modular inversion
and evaluates jumps in the coordinate x + 1.

```sh
set -e
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp forward.cpp -lgmpxx -lgmp -o forward
gcc -std=c17 -O3 -march=native -Wall -Wextra -fopenmp forward_check.c -lgmp -o forward_check
./forward 0 8192 268435456 8 > first.txt
./forward_check 0 8192 6 > second.txt
python3 -B replay.py --first first.txt --second second.txt
```

The initial two arguments specify a half-open range of piece numbers.
The C++ program also takes the piece length, which must be 268435456
for complete records. The last argument is the thread count, 1 to 8
for C++ and 1 to 6 for C. Batches can be split and supplied as multiple
files after each option. Use only logs from successful runs. The following
shorter check covers one complete piece.

```sh
set -e
./forward 0 1 268435456 1 > start.txt
./forward_check 0 1 1 > start_check.txt
python3 -B replay.py --prefix --first start.txt --second start_check.txt
```

This reports `PREFIX ONLY`. Omit `--prefix` to require the whole range
and the published digest. The stored batches preserve the summary
records and run times. The C header and trailer use the public program
label `check`.

### Forward record format

A C++ line beginning with `S` gives the piece number, its two position
bounds, the initial anchor, final recurrence value and next anchor
(the three wide integers have hexadecimal high and low halves).
Next come seven witness counts for levels 0 through 6, total shortcut
steps, latest successful inspection, fallback count and the hexadecimal
sum of inputs plus witness lengths modulo 2^64. A C line beginning with
`piece` gives the number, three decimal endpoint values, total steps,
latest inspection, fallbacks, hexadecimal sum of inputs alone, then the
seven counts.

For the common digest, sort by piece number. Each line contains its
decimal number, one space and the Python tuple
`(slack, counts, steps, latest, fallbacks, input_sum)` with a final LF.
The slack is the next anchor minus the final recurrence value. The counts
form a nested tuple. All fields are decimal. The C++ sum is reduced by the
step total modulo 2^64 before comparison. The normalized SHA-256 is
`68b16adb28fd604a637a5e970268a7830de08b697d3046e1041d5a772e86c402`.

| Quantity | Value |
|---|---:|
| Positions in 8,192 pieces | 2,199,023,255,552 |
| Least slack, at piece 8,082 | 382,939,822 |
| Descent witnesses | 1,710,269,277,385 |
| Shortcut steps | 66,509,164,161,228 |
| Latest successful inspection | 720 |
| Arbitrary-precision restarts | 0 |

## Recompute the three grids

Run these commands from this directory on a 64-bit Linux system with
GCC supporting C++20, unsigned and signed 128-bit integers, OpenMP,
GMP with C++ headers, and Python 3.9 or newer. The verifier uses only
the Python standard library. The sweep reads no files.

```sh
set -e
python3 controls.py
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp sweep.cpp -lgmpxx -lgmp -o sweep
export OMP_NUM_THREADS=8 OMP_DYNAMIC=false OMP_WAIT_POLICY=PASSIVE
./sweep 0 > row0.txt
python3 verify.py 0 row0.txt
./sweep 1 > row1.txt
python3 verify.py 1 row1.txt
./sweep 2 > row2.txt
python3 verify.py 2 row2.txt
```

Choose the thread count to suit the machine. The computations used
an AMD EPYC 9224 with GCC 15.2.0 and GMP 6.3.0.
Row 0 ran in 264.05 seconds with 24 threads. Row 1 took 5268.72 seconds
of wall time including a restart. It began with 24 workers, was limited to
eight CPUs and resumed with eight workers after 1,516 complete chunks.
The only change at restart was to set the initial `lo` in the OpenMP loop
to 813896302592. The two parts were joined in order. The published command
uses a single run starting at zero.
Row 2 ran on eight threads for 17056.37 seconds.
The thread count affects elapsed time and leaves the record order fixed.
The `-march=native` option is optional when building for a different CPU.

## What is checked

The small controls apply the residue calculation to two cycles of the
minus rule and one cycle of the rule with offset five. They find zero,
zero and one on-cycle crossings, respectively. All three cycles survive.
The offset-five case would be missed by reusing the quotient for offset one.

For each row, the program constructs the integer cuts in blocks of
8,192. It splits the index range whenever either block changes, including
the wrap of the rotated index. A bound on the cubic difference proves
Test 1 throughout each resulting piece. For Test 2 it enumerates a
superset of the integer crossings, tests every retained orbit and exits
with an error unless it observes a value strictly below `2^71` within
65,536 shortcut steps. The [paper](../paper/grid_bound.pdf) derives the
filter and the 12-step jump rule. It also gives an example requiring
the arbitrary-precision fallback.

Each line has 14 integers separated by single spaces, with a final LF.
The first two fields are the included and excluded endpoints of a chunk
of at most `2^29` positions. Next come the six counts at levels 0
through 5, padded by zeros, then total steps, maximum steps, number of
orbits reaching `2^120` at inspection, minimum piece margin `m`, number
of pieces and the sum of retained inputs modulo `2^64`. A position
can contribute at several levels. Each jump counts as twelve steps.
The maximum is the latest successful inspection.

Use the transcript only after the sweep exits successfully.
The verifier checks the rational comparisons, coverage and ordered
SHA-256 before printing totals. The ordered digest includes every line, with no header, footer,
timestamps or worker numbers. The original two computations used five
count columns. To match their digests on rows 0 and 1, the verifier checks
the added sixth count is zero and removes just that field before hashing.
For row 2 it hashes all 14 fields as written.

## Expected verifier output

```text
row 0 sha256 08da97909a107a231301085b830a59a3b8c51de8d62b41f14fbd65449dd39032
positions 217976794617 chunks 407 pieces 53216992
by lift 50631838255 42906123195 19793484576 total 113331446026
steps 2454708724104 maximum 576 large 0
least margin 175309944932764 sum mod 2^64 11711290040364753566
row 1 sha256 8805e85639941affb1f5faf6faf15d2b67da8e3c99a03e6c0a3a0cd8d98e69f1
positions 1411629234715 chunks 2630 pieces 344636044
by lift 349557986750 342857563641 322758596259 262460575061 91300231144 total 1368934952855
steps 37661841347949 maximum 648 large 1
least margin 23489211927139 sum mod 2^64 15582340550653902053
row 2 sha256 176e4247768d02f9fe41d4dce003a80a5cdc471e0f05511be917d86bcc1b8544
positions 2605281674813 chunks 4853 pieces 636055098
by lift 648483076120 642810500879 625790199450 574726911626 421543221529 73253182785 total 2986607092389
steps 89552712090838 maximum 804 large 1
least margin 10740867073661 sum mod 2^64 16447190322521747599
```

## Independent checks

The SHA-256 of the six-level source is
`a1af507ab8796faee88f92b32358ba3ea64c27a8e1cf1b5e1d9f2c8589f2f37b`.
The four changes to the earlier scanner are the extra power, the sixth
count field, the row definition with argument selection, and dispatch
to six levels. This binary also reproduced all 407 records of row 0 with
only the sixth zero count added. The original five-level source had SHA-256
`eea712adf828f41c2432985ec91c42887d0e783e4510cebed4edf07bdeb9d60b`.
The restart with the one changed loop origin had SHA-256
`d87dd980fa07f07fdcc900e73e176bb93e8b5ce7114e52aa77a36b29cfff44c7`.

For each row, two independent implementations produced identical full
records and the same ordered digest. For row 2 the second is a
separately written C program, compiled with Clang 20.1.8 on the same
machine. It checked all 4,853 chunks against all 14 fields in 26017.95
seconds on eight threads, with no Test 1 failure and no exact crossing
outside the retained set.
