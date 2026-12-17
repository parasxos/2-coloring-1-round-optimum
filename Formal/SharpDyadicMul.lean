module

public import SharpDyadic

@[expose] public section


/-! Correctness of the outward rounding for products and quotients. -/

namespace Colouring.Dyadic.Box

private theorem floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) : value (a/b) ≤ value a / b := by
  have hp := scale_pos
  have hp' : (0:ℝ) < b := by exact_mod_cast hb
  have h : ((a/b:ℤ):ℝ)*b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  unfold value
  field_simp
  exact h

private theorem ceil_ge (a : ℤ) {b : ℤ} (hb : 0 < b) : value a / b ≤ value (-(-a/b)) := by
  have h := floor_le (-a) hb
  rw [val_neg,neg_div] at h
  rw [val_neg]
  linarith only [h]

private theorem mul_min {a b c d x y : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ b) (h₃ : c ≤ y) (h₄ : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y := by
  have h (z : ℝ) : min (z*c) (z*d) ≤ z*y := by
    rcases le_total 0 z with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₃ h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₄ h)
  rcases le_total 0 y with hy|hy
  · exact (min_le_left _ _).trans ((h a).trans (mul_le_mul_of_nonneg_right h₁ hy))
  · exact (min_le_right _ _).trans ((h b).trans (mul_le_mul_of_nonpos_right h₂ hy))

private theorem mul_max {a b c d x y : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ b) (h₃ : c ≤ y) (h₄ : y ≤ d) :
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h (z : ℝ) : z*y ≤ max (z*c) (z*d) := by
    rcases le_total 0 z with h|h
    · exact (mul_le_mul_of_nonneg_left h₄ h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h₃ h).trans (le_max_left _ _)
  rcases le_total 0 y with hy|hy
  · exact ((mul_le_mul_of_nonneg_right h₂ hy).trans (h b)).trans (le_max_right _ _)
  · exact ((mul_le_mul_of_nonpos_right h₁ hy).trans (h a)).trans (le_max_left _ _)

private lemma scaled_min (a b : ℤ) :
    value (min a b)/scale = min (value a/scale) (value b/scale) := by
  rw [val_min]
  exact (show Monotone (fun z : ℝ => z/(scale:ℝ)) from
    fun _ _ h => div_le_div_of_nonneg_right h scale_pos.le).map_min

private lemma scaled_max (a b : ℤ) :
    value (max a b)/scale = max (value a/scale) (value b/scale) := by
  rw [val_max]
  exact (show Monotone (fun z : ℝ => z/(scale:ℝ)) from
    fun _ _ h => div_le_div_of_nonneg_right h scale_pos.le).map_max

private lemma scaled_mul (a b : ℤ) : value (a*b)/scale = value a*value b := by
  unfold value
  rw [Int.cast_mul]
  ring

variable {a b : Box} {x y : ℝ}

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a*b).Holds (x*y) := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  have hs : (0:ℤ) < scale := by decide
  constructor
  · refine (floor_le _ hs).trans ?_
    simp only [scaled_min,scaled_mul]
    exact mul_min (ha p).1 (ha p).2 (hb q).1 (hb q).2
  · refine le_trans ?_ (ceil_ge _ hs)
    simp only [scaled_max,scaled_mul]
    exact mul_max (ha p).1 (ha p).2 (hb q).1 (hb q).2

theorem zero_holds : (0 : Box).Holds 0 := by
  change (point 0).Holds 0
  simpa using point_holds 0

theorem one_holds : (1 : Box).Holds 1 := by
  change (point 1).Holds 1
  simpa using point_holds 1

theorem ofNat_holds (n : ℕ) : (OfNat.ofNat n : Box).Holds (n:ℝ) := nat_holds n

theorem Holds.sq (ha : a.Holds x) : a.sq.Holds (x^2) := by
  rw [pow_two]
  exact (ha.mul ha).raise zero_holds (mul_self_nonneg _)

theorem Holds.cube (ha : a.Holds x) : a.cube.Holds (x^3) := by
  rw [pow_succ]
  exact ha.sq.mul ha

private lemma lower_div {l m n : ℤ} (hl : value l ≤ x) (hp : 0 < m)
    (hm : value m ≤ y) (hn : y ≤ value n) :
    value (l*scale/(if l < 0 then m else n)) ≤ x/y := by
  have hm' : 0 < value m := val_zero.symm.trans_lt (val_strict hp)
  have hy := hm'.trans_le hm
  have h (p : ℤ) (hp : 0 < p) : value (l*scale/p) ≤ value l / value p := by
    refine (floor_le _ hp).trans_eq ?_
    unfold value
    have hs := scale_pos
    rw [Int.cast_mul]
    field_simp
  apply le_trans _ (div_le_div_of_nonneg_right hl hy.le)
  split
  next h' =>
    refine (h m hp).trans ?_
    rw [div_le_div_iff₀ hm' hy]
    exact mul_le_mul_of_nonpos_left hm ((val_strict h').trans_eq val_zero).le
  next h' =>
    have hn' := hy.trans_le hn
    have h₀ : 0 < n := by
      exact val_strict.lt_iff_lt.mp (val_zero.trans_lt hn')
    exact (h n h₀).trans (div_le_div_of_nonneg_left
      (val_zero.symm.trans_le (val_mono (not_lt.mp h'))) hy hn)

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) : (a/b).Holds (x/y) := by
  intro h
  change (a.ok && b.ok && decide (0 < b.lo)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have p := ha h.1.1
  have q := hb h.1.2
  have hn := lower_div (show value (-a.hi) ≤ -x by rw [val_neg,neg_le_neg_iff]; exact p.2) h.2 q.1 q.2
  rw [neg_div] at hn
  refine ⟨lower_div p.1 h.2 q.1 q.2,?_⟩
  change x/y ≤ value (-(-a.hi*scale/(if -a.hi < 0 then b.lo else b.hi)))
  rw [val_neg]
  linarith only [hn]

#print axioms Holds.mul
#print axioms Holds.div
end Colouring.Dyadic.Box
