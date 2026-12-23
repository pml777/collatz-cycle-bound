# A rotating-cut method and a new lower bound for the length of Collatz cycles

P. Levchenko · Version 1.3 · 23 December 2026

[Paper (PDF)](paper/grid_bound.pdf) · [Lean theorem](lean/Joined.lean) · [Code and replay instructions](code/README.md) · [Paper DOI (all versions)](https://doi.org/10.5281/zenodo.25468477) · [Software DOI (all versions)](https://doi.org/10.5281/zenodo.25451873)

Every nontrivial positive Collatz cycle has at least **2,396,860,564,955
odd terms** and **3,798,934,114,911 shortcut steps**. Counting the
halving after an odd step separately gives at least 6,195,794,679,866 steps.

The odd-term bound is 1.458 times the earlier 1,643,749,725,074 at the
same verified floor, using [Barina's convergence verification below
2^71](https://doi.org/10.1007/s11227-025-07337-0). Section 5 joins
part of the grid of row 2 to a forward sequence of 2^41 comparisons.
The bound allows equality and leaves the existence of longer cycles open.

## Check the files and replay the recorded computations

From the repository root, with Python 3.9 or later and GNU Coreutils, run

```sh
sha256sum -c SHA256SUMS
python3 -B code/controls.py
python3 -B code/replay.py
```

The [transcripts](code/certificates/) cover all three grids and both
implementations of the forward calculation. The replay verifies coverage,
the joins, record agreement and the published digests. The [native
programs](code/README.md) repeat the interior descent tests.

## Check the deduction in Lean

With Elan installed, run the following in a fresh checkout.

```sh
cd lean
lake exe cache get Mathlib.Logic.Function.Iterate Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Data.Nat.ModEq Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity
lake build
lake env lean -DwarningAsError=true Joined.lean
```

Lean 4.19.0 and the dependency revisions are pinned. The optional cache
command fetches precompiled dependencies. The theorem
`Collatz.Composite.cycle_bound` in [Joined.lean](lean/Joined.lean)
deduces the three lengths for a positive return from a starting value
greater than 2. The proof uses three external inputs.

* [Test2](lean/Joined/Polynomial.lean) says that the integer crossings
  on the printed row 2 fall below the floor within 65,536 steps.
* [ArcTest](lean/Joined.lean) requires the [forward pieces](lean/Joined/Forward.lean)
  with their bounds, recurrences, joins and descent witnesses.
* [Below](lean/Joined/Orbit.lean) states that every positive integer
  below 2^71 reaches 1.

Lean checks the row 2 cubic band and high-level inequality, the combined
schedule, the power comparisons and the length deduction. Native program
execution and the published convergence verification remain outside Lean.
The final axiom report lists `propext`, `Classical.choice` and `Quot.sound`.

The earlier [single-grid files](lean/FibreBarrierRow.lean) remain available.
The [Lean 4.37.1 port](https://github.com/pml777/collatz-cycle-bound-lean)
and [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000057)
cover the earlier row 2 deduction only.

## Build the paper

With Python 3 and TeX Live 2025, run `python3 paper/build.py` from the
repository root. This produces the [PDF](paper/grid_bound.pdf) and
[two-file source archive](arxiv/grid_bound.tar.gz) with the manuscript
and prepared bibliography. The accompanying [metadata](arxiv/metadata.txt)
describes this release.

The [license](LICENSE) is MIT for the software and CC BY 4.0 for the paper.
