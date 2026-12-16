# Standalone statement of the result

`ExactOptimum.lean` states the result in three theorems and proves none of
them. It imports only `Flin.lean`, which holds the model of Flin et al., and
Mathlib. It can be read without the rest of the project.

- `Colouring.Challenge.exact_optimum`: for every pair (r, u) with r > 0,
  r³ + 3r = 1, 0.2546266 < u < 0.2546267 and
  (4 − 6r²)u³ − 9u² + 6u − 1 = 0, the optimum `pStar` equals
  1/4 − u(1−u)²/16.
- `Colouring.Challenge.parameters_exist`: such a pair exists.
- `Colouring.Challenge.attained`: some one-round algorithm attains `pStar`.

`../Solution/ExactOptimum.lean` proves the same three statements, under the
same names, from `Colouring.unrestricted_optimum`, `Colouring.parameters` and
`Colouring.Tree.tree_optimal`.

## Comparing the statements

From `Formal/`, after `lake exe cache get`:

```sh
python3 ComparatorChallenges/check.py --jobs 4
```

The script compiles both files and everything they import in a fresh folder,
then runs `compare.lean`. That program loads the two modules separately and
checks three things for each theorem. The statement is the same in both. The
project definitions that occur in the statement are the same in both. The
proof uses no axiom other than `propext`, `Quot.sound` and
`Classical.choice`. A successful run ends with `PASS`.

This comparison has no sandbox and does not replay the proofs in the kernel.
`recheck.py` replays the theorems that the three proofs are derived from.

## Comparator

`ExactOptimum.json` is a configuration for
[Comparator](https://github.com/leanprover/comparator). It has not been run.
Comparator needs Linux, and it builds both modules with `lake build`, which
requires every module of the project to be a Lake target. This project is
compiled by `recheck.py` and not by Lake. Until that changes, the comparison
above is the available check of the statement.
