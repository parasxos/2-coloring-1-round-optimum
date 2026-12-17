module

public import Mathlib

@[expose] public section

/-!
# Statement: the exact optimum for 2-coloring cycles in one round

This file states the result and proves nothing. It imports only Mathlib.

The model is that of Flin, Raevskaya, Stimpert, Suomela and Yang
(arXiv:2603.04235). Its definitions, `Rand`, `Color`, `Samples`,
`ClassicalAlgorithm`, `ClassicalAlgorithm.pEvent`, `ClassicalAlgorithm.p` and
`ClassicalAlgorithm.pStar`, are copied unchanged, with their docstrings, from
`Distributed2Coloring/Definitions.lean` of
https://github.com/suomela/2-coloring-1-round
(Copyright (c) 2026 Jukka Suomela, MIT license, see `LICENSE-Suomela`).

Every node of a directed cycle of length at least four draws an independent
uniform label in `[0,1]` and applies one measurable rule to its own label and
those of its two neighbors to choose one of two colors. `p` is the probability
that the two ends of an edge receive the same color, and `pStar` is the
infimum of `p` over all rules.

The three statements at the end are proved in `Solution/ExactOptimum.lean`.
-/

namespace Distributed2Coloring

open MeasureTheory
open scoped unitInterval

/-!
## One-round classical algorithms

`Rand` is the unit interval `[0,1]` (as a measurable space). A `ClassicalAlgorithm` is a measurable
local rule `f : Rand × Rand × Rand → Fin 2` applied to i.i.d. labels on the directed cycle.

The quantity `ClassicalAlgorithm.p alg` is the probability that an oriented edge is monochromatic:
`alg.f` agrees on consecutive windows `(x₀,x₁,x₂)` and `(x₁,x₂,x₃)` under i.i.d. labels.
-/

/-- The source of local randomness for one-round algorithms: the unit interval `[0,1]`. -/
abbrev Rand : Type := I

/-- The two output colors. -/
abbrev Color := Fin 2

/-- A seed assignment of i.i.d. labels to `n` vertices. -/
abbrev Samples (n : ℕ) : Type := Fin n → Rand

/--
A one-round *classical* distributed algorithm for 2-coloring the directed cycle.

It is a measurable local rule `f` that reads the three labels on a directed length-2 neighborhood
and outputs one of two colors.
-/
structure ClassicalAlgorithm where
  f : Rand × Rand × Rand → Color
  measurable_f : Measurable f

namespace ClassicalAlgorithm

/--
The event that a fixed oriented edge is monochromatic.

We represent an oriented edge by four consecutive i.i.d. labels `x 0, x 1, x 2, x 3`; the two
endpoints apply the same local rule to the overlapping triples `(x0,x1,x2)` and `(x1,x2,x3)`.
-/
def pEvent (alg : ClassicalAlgorithm) : Set (Samples 4) :=
  {x | alg.f (x 0, x 1, x 2) = alg.f (x 1, x 2, x 3)}

/-- The monochromatic-edge probability of a one-round algorithm on the directed cycle. -/
noncomputable def p (alg : ClassicalAlgorithm) : ENNReal :=
  (volume : Measure (Samples 4)) (pEvent alg)


/--
The optimal monochromatic-edge probability over all one-round `ClassicalAlgorithm`s.

This corresponds to the quantity `p⋆ := inf_f p(f)` in `theory/report/manuscript.tex`, where the
infimum ranges over all measurable local rules.
-/
noncomputable def pStar : ENNReal :=
  sInf (Set.range ClassicalAlgorithm.p)

end ClassicalAlgorithm
end Distributed2Coloring

open Distributed2Coloring

namespace Colouring.Challenge

/-- For every pair `(r, u)` that satisfies the two cubic constraints, the
optimal monochromatic-edge probability over all one-round algorithms is
`1/4 - u (1-u)^2 / 16`. -/
theorem exact_optimum (r u : ℝ) (hr : 0 < r) (hcubic : r ^ 3 + 3 * r = 1)
    (hlow : 0.2546266 < u) (hhigh : u < 0.2546267)
    (hroot : (4 - 6 * r ^ 2) * u ^ 3 - 9 * u ^ 2 + 6 * u - 1 = 0) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (1 / 4 - u * (1 - u) ^ 2 / 16) := by
  sorry

/-- The constraints of `exact_optimum` have a solution, so that statement is
not vacuous. -/
theorem parameters_exist :
    ∃ r u : ℝ, 0 < r ∧ r ^ 3 + 3 * r = 1 ∧ 0.2546266 < u ∧ u < 0.2546267 ∧
      (4 - 6 * r ^ 2) * u ^ 3 - 9 * u ^ 2 + 6 * u - 1 = 0 := by
  sorry

/-- The optimum is attained by a one-round algorithm. -/
theorem attained : ∃ alg : ClassicalAlgorithm, alg.p = ClassicalAlgorithm.pStar := by
  sorry

end Colouring.Challenge
