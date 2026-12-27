# Collatz cycle bounds

## At least 229 runs of equal halving counts in every nontrivial positive Collatz cycle

P. Levchenko · 27 December 2026

[Paper](runs/runs.pdf) · [LaTeX source](runs/runs.tex) · [Computation and both replays](runs/README.md) · [Lean deduction](runs/lean/Runs.lean) · [Tag runs-229](https://github.com/pml777/collatz-cycle-bound/tree/runs-229)

A run is a maximal cyclic group of identical halving counts between consecutive odd terms. This revision raises the [previous bound of 224](https://doi.org/10.5281/zenodo.25671640) to **229**. It uses Barina’s convergence verification below 2⁷¹ and Lemma 12 of Simons and de Weger (2005). No bound on the individual halving counts or on the length of a cycle is needed as an input.

The closest comparison at 228 runs falls short by 270,592,286,968,622,624 odd steps. At 229 runs one pair of step counts survives the comparison. Whether any cycle realizes that pair remains open.

The [224-run edition](runs-224/README.md) is preserved separately.

---

# A rotating-cut method and a new lower bound for the length of Collatz cycles

P. Levchenko · Version 1.4 · 24 December 2026

[Paper](paper/grid_bound.pdf) · [Lean deduction](lean/Shifted.lean) · [Reproduction](code/README.md) · [Paper DOI](https://doi.org/10.5281/zenodo.25468477) · [Software DOI](https://doi.org/10.5281/zenodo.25588935)

Every nontrivial positive Collatz cycle has at least **11,571,718,688,839 odd terms** and **18,340,740,190,704 shortcut steps**.
Counting the halving after an odd step separately gives at least **29,912,458,879,543 ordinary steps**.

This raises the [version 1.3](https://github.com/pml777/collatz-cycle-bound/releases/tag/v1.3)
odd-term bound of 2,396,860,564,955 by a factor of 4.828 at the same
verified floor of 2⁷¹. The argument uses
[Barina's convergence verification](https://doi.org/10.1007/s11227-025-07337-0).
The bound allows equality. It leaves the existence of longer cycles open.

## Choosing the stopping time

The new grid compares upper bounds on `x − 2` at a succession of positions.
An odd step adds three in the doubled shifted coordinate. A halving subtracts two.
We use [S. R. Bonam's variable stopping rule, v1.1.0](https://doi.org/10.5281/zenodo.25577054)
to choose a prefix on which the net correction fits the available margin.
At high levels a prefix of at most 91 steps suffices. At lower levels only
one integer at an address can require a descent witness. Sections 6 and 7
of the paper give the proof and computation.

## Check the records

From the repository root with Python 3.9 or later and GNU Coreutils, run

```sh
sha256sum -c SHA256SUMS
python3 -B code/shifted/replay.py
python3 -B code/controls.py
python3 -B code/replay.py
```

The [row 8 replay](code/shifted/replay.py) checks the ordered transcript,
the arithmetic, the five independently recomputed sample records and the
digest. The [native programs](code/README.md) repeat the actual orbit
tests. The last two commands check the earlier calculations.

## Check the proof

In a fresh checkout with Elan installed, run

```sh
cd lean
lake exe cache get Mathlib.Logic.Function.Iterate Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Data.Nat.ModEq Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity
lake build
lake env lean -DwarningAsError=true Shifted.lean
```

Lean 4.19.0 and the dependency revisions are pinned. The cache command is
optional. The theorem `Collatz.Composite.RowEight.bound` in
[Shifted.lean](lean/Shifted.lean) proves all three counts for a positive
return of a starting value greater than two from two external hypotheses.

* [Below](lean/Joined/Orbit.lean) states that every positive integer below 2⁷¹ reaches 1.
* [Sweep](lean/Shifted.lean) states that every required odd input, coprime to three, remaining above the floor for 65,536 steps satisfies the 16-step test at its source address.

Lean checks the printed cubic, the growth estimates, the 91-step stopping
rule, the motion of the index and the length deduction. The native
execution and the published convergence verification remain external.
The final axiom report lists `propext`, `Classical.choice` and `Quot.sound`.

[Joined.lean](lean/Joined.lean) and [FibreBarrierRow.lean](lean/FibreBarrierRow.lean)
retain the earlier results. The [Lean 4.37.1 port](https://github.com/pml777/collatz-cycle-bound-lean)
and [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000057)
cover the earlier row 2 deduction only.

## Build the paper

With Python 3 and TeX Live 2025, run `python3 paper/build.py` from the
repository root. This produces the [PDF](paper/grid_bound.pdf) and
[two-file source archive](arxiv/grid_bound.tar.gz) with the manuscript and
prepared bibliography. The [metadata](arxiv/metadata.txt) describes this
edition. The [license](LICENSE) is MIT for the software and CC BY 4.0 for the paper.
