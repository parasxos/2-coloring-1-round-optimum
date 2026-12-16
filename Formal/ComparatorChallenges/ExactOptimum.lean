import Flin

/-!
# Challenge statement: the exact optimum for 2-coloring cycles in one round

This file states the main result and proves nothing. It imports only
`Flin.lean`, which contains the model of Flin, Raevskaya, Stimpert, Suomela
and Yang (`ClassicalAlgorithm`, `p`, `pStar`), and Mathlib.

The proofs of the three statements are in `Solution/ExactOptimum.lean`.
-/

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
