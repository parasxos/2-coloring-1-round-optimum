module

public import Colouring.Orbit

@[expose] public section


namespace Colouring
noncomputable section
variable {n : ℕ}

theorem orbit_nonneg (q : Quad n) (h : ∀ a b c d, 0 ≤ q a b c d)
    (a b c d : Fin n) : 0 ≤ orbitSum q a b c d := by
  unfold orbitSum
  repeat' first | apply add_nonneg | apply h

theorem ordered_base (f : Rule n) (a b c d : Fin n)
    (ab : a < b) (bc : b < c) (cd : c < d) :
    orbitSum (pairCost (base f)) a b c d =
      8 - 2 * (rise (f a b c) (f b c d) + rise (f c b a) (f d c b)) := by
  have ac := lt_trans ab bc
  have bd := lt_trans bc cd
  have ad := lt_trans ab bd
  have opp (x : Bool) : agree false x + agree true x = 1 := by cases x <;> norm_num [agree]
  have mirror (x : Bool) : agree x false = agree false x := by cases x <;> simp [agree]
  have stay (x y : Bool) : agree x y + agree true x + agree false y = 2 - 2 * rise x y := by
    cases x <;> cases y <;> norm_num [agree, rise]
  have opposite : agree false true = 0 := by norm_num [agree]
  have opposite' : agree true false = 0 := by norm_num [agree]
  have rev (x y : Bool) : agree x y = agree y x := by cases x <;> cases y <;> simp [agree]
  simp only [orbitSum, pairCost, base, ab, bc, cd, ac, bd, ad, ab.not_gt, bc.not_gt, cd.not_gt,
    ac.not_gt, bd.not_gt, ad.not_gt, and_self, false_and, and_false, ite_true, ite_false,
    opposite, opposite', add_zero]
  linarith only [stay (f a b c) (f b c d), stay (f c b a) (f d c b),
    rev (f d c b) (f c b a), mirror (f b c d),
    opp (f a b d), opp (f a c d), opp (f d b a), opp (f d c a),
    mirror (f a b d), mirror (f a c d), rev (f d b a) true,
    rev (f d c a) true, rev (f c b a) true]

theorem baseline_bound (f : Rule n) :
    8 * total (@inc4 n) - 2 * (total (ascend f) + total (ascend (reverseRule f)))
      ≤ total (pairCost (base f)) := by
  have H : ∀ a b c d, 8 * orbitSum inc4 a b c d -
      2 * (orbitSum (ascend f) a b c d + orbitSum (ascend (reverseRule f)) a b c d)
      ≤ orbitSum (pairCost (base f)) a b c d := by
    apply by_sorting
    · intro a b c d h
      simpa only [swap0 _ a b c d] using h
    · intro a b c d h
      simpa only [swap1 _ a b c d] using h
    · intro a b c d h
      simpa only [swap2 _ a b c d] using h
    intro a b c d ab bc cd
    have e := orbit_on_sorted a b c d ab bc cd
    rw [e inc4 (by intros; simp_all only [inc4, ite_false]),
        e (ascend f) (by intros; simp_all only [ascend, ite_false]),
        e (ascend (reverseRule f)) (by intros; simp_all only [ascend, ite_false])]
    by_cases h : chain4 a b c d
    · rw [ordered_base f a b c d h.1 h.2.1 h.2.2]
      simp [inc4, ascend, h, reverseRule]
    · simp only [inc4, ascend, h, ite_false, mul_zero, add_zero, sub_zero]
      exact orbit_nonneg _ (by intros; unfold pairCost agree; split <;> norm_num) _ _ _ _
  have B := total_le H
  rw [total_sub, total_mul, total_mul, total_add, total_orbit, total_orbit,
    total_orbit, total_orbit] at B
  linarith only [B]
end
end Colouring
