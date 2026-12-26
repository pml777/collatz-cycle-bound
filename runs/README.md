# At least 211 runs of equal halving counts in every nontrivial positive Collatz cycle

P. Levchenko · 26 December 2026 · [Note](runs211.pdf) · [Source](runs211.typ) · [Lean deduction](lean/Runs.lean)

For each odd number in a cycle, count all the divisions by two after the multiplication by three and addition of one. A run is a maximal cyclic block of equal counts. A list such as `1 1 1 | 2 | 1 1 | 4` has four runs. That example comes from the auxiliary rule with subtraction of one, as explained on page 1. The bound of **211 runs** concerns every nontrivial positive cycle of the usual Collatz map, with no restriction on the halving counts.

The proof uses [Barina’s verification below 2⁷¹](https://doi.org/10.1007/s11227-025-07337-0) and [Simons and de Weger, Lemma 12](https://doi.org/10.4064/aa117-1-3). It is independent of the rotating-cut length bound. See the note for the distinction from local minima and the related preprints.

## Reproduce the result

From this directory run

```sh
bash replay.sh
```

Use Python 3.10 or later, g++ with C++17 and the GMP C++ development files on a 64-bit platform with 64-bit GMP limbs. Keep assertions enabled and use a temporary directory that permits execution. Lean 4.19.0 is pinned in [lean/lean-toolchain](lean/lean-toolchain). Only the Lean standard distribution is needed. The reference build used Python 3.14.3 and g++ 15.2.0 on Linux.

The script runs the following checks and stops on a mismatch.

1. [The first driver](code/Q298_RUN_BOUND_XF3.py) compiles [the modular checker](code/Q298_RUN_BOUND_XF3.cpp) and builds 89 rows. The [first output](code/Q298_RUN_BOUND_XF3.txt) also contains earlier estimates, fixed-pair comparisons and controls. These extra comparisons do not supply hypotheses for 211.
2. [The second driver](code/Q298_ENDINGS_XF3.py) reads the rebuilt first transcript, checks its row parameters, verifies 57 further rows and prints [the five comparisons](code/Q298_ENDINGS_XF3.txt). Each `GRID` line gives the addition, row type, initial height limit, bound on rising steps, number of blocks tested and bisection count. The proof uses the 107 rows with addition 1 and type 1 or 4.
3. [The extractor](code/certificate.py) checks the logarithm bounds by exact rational series, evaluates the two arc tables, and prints [six determinant witnesses and five line bounds](code/certificate.txt). Each arc table starts at two runs and ends at 210. [The replay](check.py) compares all transcripts byte for byte and checks the data in the Lean and paper sources.
4. Lean verifies the deduction and the script compares its [axiom report](lean/axioms.txt). For just this step run `cd lean && lean -j2 Runs.lean`.

## What Lean proves

`Runs.run_bound` deduces `211 ≤ R` from `Runs.CycleInputs`. Here `k` counts odd steps, `t` counts shortcut steps, `R` counts runs and `low b` counts starts up to height `b`. The hypotheses encode the positive gap, the charge estimates of §2, the partition into marked arcs with the computed single-arc bounds of §§3–4, and the elementary rise and height estimates for the tail in §5.

Lean checks the six determinant witnesses, the gap implications for arbitrary integer counts, all five affine bounds over the supplied arc tables, the sum over every permitted division into arcs, the comparisons in §5 and the induction for all larger sizes. Section 6 explains the external work. The translation from a true cycle, real analysis, published inputs, modular computation and production of the arc tables are outside the formal proof.

## Rebuild the note

With Typst 0.13.1 and its bundled fonts run

```sh
typst compile --ignore-system-fonts --creation-timestamp 1798243200 runs211.typ runs211.pdf
```

The [license](../LICENSE) is MIT for software and CC BY 4.0 for the paper.
