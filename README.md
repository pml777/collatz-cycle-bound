# A rotating-cut method and a new lower bound for the length of Collatz cycles

Paper: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25468477.svg)](https://doi.org/10.5281/zenodo.25468477) · Code archive: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25451873.svg)](https://doi.org/10.5281/zenodo.25451873) · Lean proof: [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000057.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000057)

[Read the paper](paper/grid_bound.pdf) · [Reproduce the three computations](code/README.md) · [Source code](https://github.com/pml777/collatz-cycle-bound)

A finite test on upper bounds for `4x+1` yields a one-step inequality for
the shortcut Collatz map. Applied at the floor `2^71`, it gives at least
**1,643,749,725,074 odd terms** in a nontrivial positive cycle, using
[Barina's published convergence verification](https://doi.org/10.1007/s11227-025-07337-0).
For each grid, two independent implementations agree on every record
and the ordered digest.
The bound allows equality and leaves the existence of longer cycles open.

## Build the paper

With Python 3 and TeX Live 2025, run `python3 paper/build.py` from this
directory. This builds the PDF and `arxiv/grid_bound.tar.gz` locally.
The archive contains the manuscript and its prepared BibTeX bibliography.
The [metadata](arxiv/metadata.txt) is separate. The title page and PDF
author field both use the single `\paperauthor` definition in
[grid_bound.tex](paper/grid_bound.tex).

## Check the deduction in Lean

With Elan installed, run the following in a fresh checkout.

```sh
cd lean
lake exe cache get Mathlib.Logic.Function.Iterate Mathlib.Data.Nat.Find Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake build
```

Lean 4.19.0 and the dependency revisions are pinned. The cache command
downloads precompiled dependencies and is optional. The
[step inequality](lean/FibreBarrier.lean) assumes the band and both tests.
The [arithmetic](lean/FibreBarrierRow.lean) includes the crossing filter,
jump identity and determinant argument. The cycle length deduction takes
the strict comparison from the cycle product and logarithms as an input.
The native sweeps and the external convergence verification are outside Lean.

A port to Lean 4.37.1 is at
[pml777/collatz-cycle-bound-lean](https://github.com/pml777/collatz-cycle-bound-lean).
It adds the row 2 corollary as a separate theorem and is registered in Palomar as
[PALOMAR-2026-12-21-000057](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000057).
The registration covers the same deduction from the tests, not the native sweeps.

The [license](LICENSE) is MIT for the software and CC BY 4.0 for the paper.
