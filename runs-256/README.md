# At least 256 runs of equal halving counts in every nontrivial positive Collatz cycle

P. Levchenko · [Paper](runs.pdf) · [LaTeX source](runs.tex) · [References](refs.bib)

For each odd term, count the halvings before the next odd term. A run is a maximal cyclic group of equal counts. The lower bound of **256** uses the completed tables, including two blocks that ran longer than an hour. With the cuts fixed, granting additional rows within the tested precision limits still leaves a gap at the next comparison. A larger proposed row would clear that numerical comparison. Its residue exclusion remains unproved. The timings give no general lower bound on computation time.

## Check the files and the deductions

Use 64-bit Linux, Python 3.10 or later with assertions enabled, Bash, GNU coreutils and diffutils, and Lean 4.19.0. In this directory run

```sh
bash verify.sh
```

This checks [the manifest](SHA256SUMS), runs [the arithmetic checks](check.py) and compares both Lean axiom reports with their expected values. [The final calculation](code/lift.txt) is the numerical reference for this edition. Earlier transcripts document the intermediate tables. The paper's single headline macro is checked against the two budgets in the final calculation. The check compares the manuscript and Lean inputs with all nine period intervals, 72 initial comparisons, 41 ordered height updates and two complete traversal outputs.

The following commands can also be run separately. The PDF rebuild uses pdfLaTeX and BibTeX from TeX Live 2025.

```sh
python3 -B check.py
python3 -B controls.py
python3 -B build.py
```

The alteration tests in [controls.py](controls.py) change data in memory or in a temporary directory. They require rejection of incorrect marks, splits, block coverage, arc bounds and traversal outcomes.

## Numerical replay

To regenerate the numerical evidence, install GNU C++17 and GMP with its C++ headers and 64-bit limbs. Use an executable temporary directory. The small controls use examples with known outcomes. The full primary replay includes several large searches and uses one worker by default.

```sh
python3 -B replay.py controls
python3 -B replay.py all
```

To repeat one part, replace `all` by a stage below. The base and initial nine single-descent rows accept `--jobs N` for concurrent checking. More simultaneous blocks use more memory.

| Stage | Computation |
|---|---|
| `base` | 46 small and 34 large residue rows from [the previous edition](https://github.com/pml777/collatz-cycle-bound/tree/runs-229/runs) |
| `single` | 81, 868 and 3,615 single-descent blocks, covering 9, 14 and 25 rows |
| `double` | 17 and 24 blocks for the two pairs of two-descent rows, including the subdivided blocks |
| `lift` | 269 blocks for the final nine two-descent rows, compiled with `-DEXTENDED_HEIGHT` |
| `windows` | 35 paired checks, 35 longer windows and six four-group updates |
| `prefix` | Two full progressions and the separately capped trial |

The lift permits row heights through 28,000,000 while bounding the modulus precision by 22,025,908. The row at 27,111,132 needs just one block at precision 21,812,771. It has 371,960,909 right and 350,148,138 left entries. Allow at least 5 GiB for this job. The [measured times](timings.csv) separate elapsed time after admission from the overall span of the seven jobs. Times refer to the hardware and load of that calculation.

The 80 original inequalities have two implementations. Of the next 98 blocks, the separate numerical check reran 44 and matched 54 against their original timed outputs. It regenerated all 4,776 later blocks. It also reran the ordered residue tests and both complete traversals. The [traversal file](code/ordered_cuts.prefix) has two zero-survivor lines. Its last line marks the incomplete next-budget trial at call 100,000,001. No exclusion uses that trial. The node count beyond the stop is computed by recurrence.

## Scope of Lean

[Runs.run_bound](lean/Runs.lean) deduces the bound from `CycleInputs`. It checks ten determinant witnesses, the short-arc sum on arbitrary partitions, the forced mark counts and sorted charge comparisons, the alternatives for the longest arc, all nine intervals and the implication for large periods. [Cuts.arithmetic](lean/Cuts.lean) checks the margins of all 72 supplied bounds, 41 successive height updates and the two lists of thresholds.

The cycle interpretation, verification range, logarithm enclosures, charge estimates, bounds for individual arcs including the effects of the two openings, numerical searches and analytic input for large periods remain external. A match between saved outputs alone cannot establish the absence of a residue collision or surviving progression.
