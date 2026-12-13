# The exact optimum for 2-coloring cycles in one round

Paris Moschovakos (CERN), with two frontier AI models

Flin, Raevskaya, Stimpert, Suomela and Yang showed in March 2026
([arXiv:2603.04235](https://arxiv.org/abs/2603.04235)) that the best one-round
randomized algorithm for 2-coloring a directed cycle leaves a fraction p* of
monochromatic edges with 0.23879 ≤ p* < 0.24118. The exact value was open.

I found it together with two frontier AI models.

    p* = 1/4 − u(1−u)²/16 = 0.2411583850844628...

Here r is the positive root of r³ + 3r = 1 and u is the root of
(4 − 6r²)u³ − 9u² + 6u − 1 = 0 near 0.2546. An explicit algorithm attains it.

The proof is in Lean 4. It builds from source, passes a full kernel replay and
uses only the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The problem definitions are those of Suomela and coauthors,
unchanged.

There is no human-readable proof yet, and no outside mathematician has
reviewed it.

## The theorems

In `Formal/TreeExact.lean` and `Formal/TreeAttainment.lean`:

```lean
theorem Colouring.unrestricted_optimum {x k : ℝ} (p : Parameters x k) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) ∧ IsLeast uniformScores (P k)

theorem Colouring.pStar_exact :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P Tree.u)

theorem Colouring.Tree.tree_optimal :
    algorithm.p = ClassicalAlgorithm.pStar ∧
    algorithm.p = ENNReal.ofReal (1/4-u*(1-u)^2/16) ∧
    ∀ a : ClassicalAlgorithm, algorithm.p ≤ a.p
```

with, in `Formal/Target.lean`,

```lean
def Parameters (x k : ℝ) : Prop :=
  0 < x ∧ x^3+3*x = 1 ∧ 0.2546266 < k ∧ k < 0.2546267 ∧
  (4-6*x^2)*k^3-9*k^2+6*k-1 = 0

def P (k : ℝ) := 1/4 - k*(1-k)^2/16
```

`Parameters` has exactly one solution, by `parameters` and `parameters_unique`.

## What to read

Three short files show exactly what is claimed.

- `Formal/Flin.lean`: the model and `pStar`. These are the definitions of
  [suomela/2-coloring-1-round](https://github.com/suomela/2-coloring-1-round),
  copied unchanged.
- `Formal/Target.lean`: `Parameters`, `P` and the statement `Exact`.
- `Formal/TreeExact.lean`: the final theorems.

## Check it yourself

You need Git, [elan](https://github.com/leanprover/elan) and Python 3.

```sh
cd Formal
lake exe cache get
python3 recheck.py --only-fresh
```

The first command fetches the pinned Mathlib build. The second copies the
sources to a fresh folder, compiles all 1,485 modules, prints the axioms of
782 declarations and replays everything from an empty environment with
`leanchecker --fresh`. It ends with `Fresh replay passed`. Expect several
hours on a laptop.

Lean 4.34.1 and Mathlib `d13f23b` are pinned in `Formal/lean-toolchain` and
`Formal/lake-manifest.json`.

## Credit

The problem, the bounds and the Lean definitions of the model are due to
Flin, Raevskaya, Stimpert, Suomela and Yang. The exact value and its proof
were found and formalized with two frontier AI models.

## License

Apache 2.0, see `LICENSE`. `Formal/Flin.lean` contains excerpts from
suomela/2-coloring-1-round under the MIT license, see
`Formal/LICENSE-Suomela`.
