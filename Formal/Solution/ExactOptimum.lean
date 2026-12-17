module

public import TreeAttainment

@[expose] public section


/-!
# Proofs of the challenge statements

The three statements of `ComparatorChallenges/ExactOptimum.lean`, with the
same names, proved from `Colouring.unrestricted_optimum`,
`Colouring.parameters` and `Colouring.Tree.tree_optimal`.
-/

open Distributed2Coloring

namespace Colouring.Challenge

theorem exact_optimum (r u : ℝ) (hr : 0 < r) (hcubic : r ^ 3 + 3 * r = 1)
    (hlow : 0.2546266 < u) (hhigh : u < 0.2546267)
    (hroot : (4 - 6 * r ^ 2) * u ^ 3 - 9 * u ^ 2 + 6 * u - 1 = 0) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (1 / 4 - u * (1 - u) ^ 2 / 16) :=
  (Colouring.unrestricted_optimum (x := r) (k := u) ⟨hr, hcubic, hlow, hhigh, hroot⟩).1

theorem parameters_exist :
    ∃ r u : ℝ, 0 < r ∧ r ^ 3 + 3 * r = 1 ∧ 0.2546266 < u ∧ u < 0.2546267 ∧
      (4 - 6 * r ^ 2) * u ^ 3 - 9 * u ^ 2 + 6 * u - 1 = 0 :=
  ⟨Colouring.Tree.r, Colouring.Tree.u, Colouring.parameters⟩

theorem attained : ∃ alg : ClassicalAlgorithm, alg.p = ClassicalAlgorithm.pStar :=
  ⟨Colouring.Tree.algorithm, Colouring.Tree.tree_optimal.1⟩

end Colouring.Challenge

#print axioms Colouring.Challenge.exact_optimum
#print axioms Colouring.Challenge.parameters_exist
#print axioms Colouring.Challenge.attained
