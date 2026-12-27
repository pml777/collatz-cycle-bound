# At least 229 runs of equal halving counts in every nontrivial positive Collatz cycle

P. Levchenko · 27 December 2026 · [Paper](runs.pdf) · [LaTeX](runs.tex) · [References](refs.bib) · [Lean deduction](lean/Runs.lean)

For each odd term, count the halvings before the next odd term. Adjacent equal counts form a run, joining the ends of the list. There is no upper limit on the individual counts. The [224-run paper](https://doi.org/10.5281/zenodo.25671640) allowed one pair of step counts at 224. With the new rows every budget through 228 fails, including that pair. The narrowest comparison falls short by **270,592,286,968,622,624 odd steps**.

This proof uses [Barina’s verification below 2⁷¹](https://doi.org/10.1007/s11227-025-07337-0) and [Simons and de Weger, Lemma 12](https://doi.org/10.4064/aa117-1-3). It requires no earlier certificate or separate period bound.

## Reproduce the result

Run from the directory containing this file. Both scripts use fresh temporary directories and stop at the first discrepancy.

```sh
bash replay.sh
bash independent/replay.sh
```

Use Python 3.10 or later with assertions enabled, Bash, GNU C++17, GNU diffutils, GMP and its C++ headers with 64-bit limbs on a 64-bit Linux system. Put [Lean 4.19.0](lean/lean-toolchain) on the path. Set `TMPDIR` to an executable filesystem. The first command uses one process for large rows by default. Use `JOBS=4 bash replay.sh` for four concurrent parts if memory permits. The second uses three threads.

For a quick arithmetic check run `python3 -B check.py`. This reads the proposed numerical exclusions as inputs. Use both commands above for the full check.

## What is computed

[The driver](code/verify_rows.py) builds two integer checkers. All 80 rows apply to a single constant descent between two rises. Of these, 37 also cover two constant descents. The calculation uses the least bound among all rows covering a height.

| Input | Rows | Intervals or blocks | Right words | Left words |
|---|---:|---:|---:|---:|
| [Small certificates](code/Q303_CEILING_XF3.cert) | 46 | 7,989 | 33,867,452 | 11,852,083 |
| [Large rows](code/Q303_CEILING_XF3.rows) | 34 | 6,216 | 4,101,033,748 | 2,628,498,912 |

The [small checker](code/Q301_COVER_XF3.cpp) recomputes minima and witnesses. The [large checker](code/Q303_CEILING_XF3.cpp) recomputes the exclusions in [107 parts](code/Q303_CEILING_XF3.parts). The driver sends the row, width and inclusive block indices to the executable, then compares its complete output with the receipts. It tests deliberately insufficient rows of both types. The [arithmetic](code/Q303_CEILING_XF3.py) checks coverage, both budgets and the limits of this comparison. Its [transcript](code/Q303_CEILING_XF3.txt) is regenerated in arithmetic-only mode.

The [independent replay](independent/replay.sh) uses a separate [word checker](code/checks/Q303_U4/word_replay.cpp) with full bin keys and chains and [independent arithmetic](code/checks/Q303_U4/endpoint.py) with 672 fractional bits for logarithms. It checks every small interval and large block from the row data. It compares the regenerated [row output](independent/word_replay.txt) and [arithmetic output](independent/endpoint.txt) with the saved transcripts. [The final comparison](code/checks/Q303_U4/compare.py) tests agreement between implementations and checks the closest witness directly.

## What Lean checks

[The extractor](code/certificate.py) checks the logarithm bounds by rational arithmetic and constructs [six determinant witnesses and two tables](code/certificate.txt) of 227 arc bounds each. [The comparison](check.py) matches these to the Lean source, the five strict inequalities to the paper, and the calculations at budgets 228 and 229 to the transcript.

[Runs.run_bound](lean/Runs.lean) proves `229 ≤ R` from `Runs.CycleInputs`. The kernel checks the witnesses, affine bounds on both tables, summation over arbitrary partitions, five comparisons and the infinite tail deduction. `Runs.margin` checks the shortfall in interval four. [The separate residue lemmas](lean/Residues.lean) concern interval coverage, splitting and a two-bin exclusion given the rounding estimates. The scripts compare both axiom reports with [the first](lean/axioms.txt) and [second](lean/residues-axioms.txt) references.

The passage from a cycle to the hypotheses, the published inputs, real analysis, numerical residue exclusions, table construction and the stopping argument remain outside the main formal theorem. At budget 229 one pair of counts escapes. Ruling out that pair by extending these tables would require both a prefix longer than 96 runs and a row of height above 5,479,170. Even together, these conditions may not suffice. A different argument may go further.

Run `python3 build.py` to regenerate the PDF with pdfLaTeX and BibTeX. The reference build used TeX Live 2025. The [license](../LICENSE) is MIT for software and CC BY 4.0 for the paper.
