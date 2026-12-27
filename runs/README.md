# At least 224 runs of equal halving counts in every nontrivial positive Collatz cycle

P. Levchenko · 27 December 2026 · [Paper](runs.pdf) · [LaTeX source](runs.tex) · [References](refs.bib) · [Integer deduction](lean/Runs.lean) · [Residue lemmas](lean/Residues.lean)

Count all halvings after each odd step. Group equal adjacent counts cyclically. The example `1 1 1 | 2 | 1 1 | 4` has four runs, even if the starting point moves into the first group. This example comes from the auxiliary rule with subtraction of one. The bound **224** concerns all nontrivial positive cycles of the usual rule with addition of one.

The two external inputs are [Barina’s verification below 2⁷¹](https://doi.org/10.1007/s11227-025-07337-0) and [Simons and de Weger, Lemma 12, page 61](https://www.impan.pl/shop/publication/transaction/download/product/82263#page=11). No separate period floor is needed.

## Reproduce the result

Run these commands from this directory. The two scripts use fresh temporary directories, require Python assertions, and stop on a mismatch.

```sh
bash replay.sh
bash independent/replay.sh
```

Use Python 3.10 or later, GNU C++17 and the GMP C++ development files on a 64-bit Linux system with 64-bit GMP limbs. The temporary directory must permit execution. Lean 4.19.0 is pinned in [lean/lean-toolchain](lean/lean-toolchain). Only the Lean standard distribution is needed. The reference build used Python 3.14.3 and g++ 15.2.0.

### First implementation

[check.py](check.py) runs the following drivers from source and compares each transcript byte for byte. It rebuilds the first grid before checking any extension.

| Driver | Rows | Saved lines | Calculation |
|---|---:|---:|---|
| [RUN_BOUND](code/Q298_RUN_BOUND_XF3.py) | 89 | [209](code/Q298_RUN_BOUND_XF3.txt) | Modular checks with bisection and signed controls |
| [ENDINGS](code/Q298_ENDINGS_XF3.py) | 57 | [142](code/Q298_ENDINGS_XF3.txt) | Further rows and arc lengths at budget 210 |
| [BLOCKS](code/Q298_BLOCKS_XF3.py) | 12 | [47](code/Q298_BLOCKS_XF3.txt) | Inverse powers in batches of 40 |
| [SPLIT](code/Q298_SPLIT_XF3.py) | 99 | [229](code/Q298_SPLIT_XF3.txt) | Independent left and right lists for two descents, final five comparisons, stop at 224 |

The theorem uses the rows for addition one and types 1 and 4. These bound two rises separated by one or at most two constant descents. There are 160 and 58 rows respectively before merging equal heights and taking the smallest bound at a covering height. The other rows and signed controls serve separate checks.

[certificate.py](code/certificate.py) checks the rational logarithm bounds, constructs six gap witnesses and evaluates [three tables of 222 arc bounds](code/certificate.txt) for heights 80, 81 and 200. It also recomputes the five affine bounds. The script compares the table entries and witnesses to the Lean source and the five rows to the paper. It checks the determinant estimates at budget 224 and the two open paths in §6.

### Independent implementation

[The second replay](independent/replay.sh) reconstructs the modular rows from [158 earlier requests](independent/grid.in) and [99 additional requests](independent/split.in). The saved lists are comparison targets. The Python calculations read the regenerated lists. The code uses a separate C++ implementation, full bin keys with chains, separate log enclosures and independently computed scalar bounds. It compares all 229 lines of the final result with the first implementation. Both implementations take their row choices from the same proposed parameters.

## What Lean checks

[Runs.run_bound](lean/Runs.lean) proves `224 ≤ R` from `Runs.CycleInputs`. The inputs describe the positive gap, bounds on the sum of logarithms, decomposition into marked arcs with the supplied single-arc bounds, and growth estimates in the tail. The kernel checks the six witnesses, five affine majorants, summation for arbitrary partitions, strict comparisons and the induction for larger lengths. Its [axiom report](lean/axioms.txt) also covers the closest margin.

[Residues.lean](lean/Residues.lean) proves that regular blocks truncated at the last length cover all remaining lengths, that bisection loses no integer, and that testing the two endpoint keys suffices under the word error bounds of §3, including wraparound. It is separate from the deduction. See its [axiom report](lean/residues-axioms.txt).

The analytic estimates, the translation from a cycle, the numerical residue exclusions, the derivation of the arc tables and the additional comparison at 224 remain outside the main formal theorem. An allowed pair of counts does not exhibit a cycle.

## Build the paper

Run `python3 build.py` from the `runs` directory. The script builds [runs.tex](runs.tex) and [refs.bib](refs.bib) with pdfLaTeX and BibTeX in a temporary directory, verifies that references resolve and writes [runs.pdf](runs.pdf). The reference build used TeX Live 2025.

The paper sets the floor once in the LaTeX macro `\runfloor`. Its five interval calculations and Lean deduction use the matching 224-run data. The [211-run edition](https://github.com/pml777/collatz-cycle-bound/releases/tag/runs-211) contains its own PDF and deduction.

The [license](../LICENSE) is MIT for the software and CC BY 4.0 for the paper.
