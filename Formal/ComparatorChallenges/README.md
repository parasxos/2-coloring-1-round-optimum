# Standalone statement of the result

`ExactOptimum.lean` states the result in three theorems and proves none of
them. It imports only Mathlib. The model of Flin et al. (`ClassicalAlgorithm`,
`p`, `pStar`) is copied into it unchanged, so it can be read without the rest
of the project.

- `Colouring.Challenge.exact_optimum`: for every pair (r, u) with r > 0,
  r³ + 3r = 1, 0.2546266 < u < 0.2546267 and
  (4 − 6r²)u³ − 9u² + 6u − 1 = 0, the optimum `pStar` equals
  1/4 − u(1−u)²/16.
- `Colouring.Challenge.parameters_exist`: such a pair exists.
- `Colouring.Challenge.attained`: some one-round algorithm attains `pStar`.

`../Solution/ExactOptimum.lean` proves the same three statements, under the
same names, from `Colouring.unrestricted_optimum`, `Colouring.parameters` and
`Colouring.Tree.tree_optimal`.

## Comparator

`ExactOptimum.json` is a configuration for Comparator, which ships with Lean
as `lake comparator`. Comparator builds the two modules, exports the three
theorems with everything they depend on, checks that the proved statements
are the challenge statements and that only the permitted axioms are used, and
replays the proofs in the Lean kernel. With `--paranoid` it also replays them
in the other checkers that ship with Lean: lean4lean, nanoda, con-leche and
con-ron.

From `Formal/`, on Linux with `bubblewrap` installed:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/ExactOptimum.json --paranoid
```

It passed on 17 December 2026 with Lean 4.37.0 on macOS. Comparator's sandbox
is not available there, so that run used `--inadvisably-no-sandbox`. Every
kernel accepted the solution and the run ended with `Your solution is okay!`
after 47 minutes on 12 cores. The lines of its output that are not build
output are in `evidence/comparator-2026-12-17.log`.

An earlier version of these sources, for Lean 4.34.1, passed the separate
Comparator tool at v4.34.0 inside its sandbox on Linux on 16 December 2026.
A summary of that run is in `evidence/comparator-2026-12-16.log`.

## Comparing the statements without Comparator

`compare.lean` loads the two modules separately and checks three things for
each theorem. The statement is the same in both. The project definitions that
occur in the statement are the same in both. The proof uses no axiom other
than `propext`, `Quot.sound` and `Classical.choice`.

From `Formal/`, after `lake build Proof`:

```sh
lake env lean --run ComparatorChallenges/compare.lean
```

A successful run ends with `PASS`. This comparison has no sandbox and does
not replay the proofs in the kernel.
