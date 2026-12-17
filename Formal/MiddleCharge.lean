module

public import MiddlePositive
public import TreeReverse
public import StrictNormalTail

@[expose] public section


/-! P01. Interpolating the two split points gives one interior
split with equal charges. This avoids any limiting conventions at
the two cuts, even for zero tail heights. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau
open Intermediate
variable {f : Rule}

lemma interpolate (h : Selected f) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ∃ c ∈ Icc (lowerCut f) (edge f),
    (0 < v → v < 1 → c ∈ core f) ∧
    H f + q f*u f*(1-z₀ f)*(1-v)*a f c + t f*u f*(1-z₀ f)*v*b f c ≤
      right (flipOuter f)+right f := by
  let y := q f+u f*(1-r₀ f)-u f*(1-z₀ f)*v
  have hp := mul_pos (upos h) (show 0 < 1-z₀ f by linarith only [z_bound h])
  have hy : y-q f = u f*s₀ f+u f*(1-z₀ f)*(1-v) := by unfold y z₀; ring
  have hy' : (edge f:ℝ)-y = u f*r₀ f+u f*(1-z₀ f)*v := by
    unfold y
    linarith only [u_edge f]
  have h₁ : q f ≤ y := sub_nonneg.mp (hy.trans_ge (add_nonneg
    (mul_nonneg (upos h).le (s_pos h)) (mul_nonneg hp.le (sub_nonneg.mpr hv.2))))
  have h₂ : y ≤ (edge f:ℝ) := sub_nonneg.mp (hy'.trans_ge (add_nonneg
    (mul_nonneg (upos h).le (r_pos h)) (mul_nonneg hp.le hv.1)))
  let c : I := ⟨y,(qpos h).le.trans h₁,h₂.trans (edge f).2.2⟩
  have hc : c ∈ Icc (lowerCut f) (edge f) := ⟨h₁,h₂⟩
  refine ⟨c,hc,fun l r => ⟨?_,?_⟩,?_⟩
  · exact (show q f < y from sub_pos.mp (hy.trans_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (upos h).le (s_pos h)) (mul_pos hp (sub_pos.mpr r)))))
  · exact (show y < (edge f:ℝ) from sub_pos.mp (hy'.trans_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (upos h).le (r_pos h)) (mul_pos hp l))))
  have he := middle_split h hc
  rw [X_clip h,Y_clip h,r_id h,s_id h,show (c:ℝ) = y from rfl,hy,hy'] at he
  unfold z₀ at *
  linarith only [he]

lemma equal_charge (h : Selected f) :
    ∃ c ∈ core f, (q f+t f)*H f + scale f*(1-z₀ f)*(a f c+b f c) ≤
      (q f+t f)*(right (flipOuter f)+right f) := by
  have hq := qpos h
  have ht := tpos h
  have hp := add_pos hq ht
  have hlo := div_pos hq hp
  have hhi : q f/(q f+t f) < 1 := (div_lt_one hp).mpr (lt_add_of_pos_right _ ht)
  obtain ⟨c,_,hc,he⟩ := interpolate h ⟨hlo.le,hhi.le⟩
  refine ⟨c,hc hlo hhi,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left he hp.le)
  unfold scale
  apply le_of_eq
  field_simp
  ring

theorem same_impossible (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hr : right f ≤ d f*overflow f)
    (hl : right (flipOuter f) ≤ e f*overflow f) : False := by
  obtain ⟨c,hc,he⟩ := equal_charge h
  have hp : 0 < a f c+b f c := by
    rcases split_positive h hn hc with k|k
    · exact add_pos_of_pos_of_nonneg k (b_box f c).1
    · exact add_pos_of_nonneg_of_pos (a_box f c).1 k
  obtain ⟨_,_,hd,_,he',_⟩ := core_bounds h hc
  have hm : right (flipOuter f)+right f ≤ overflow f*(a f c+b f c) := by
    linarith only [hl,hr,mul_le_mul_of_nonneg_right (add_le_add hd he') (overflow_pos f)]
  have hw : (q f+t f)*overflow f < scale f*(1-z₀ f) := by
    linarith only [overflow_small h,mul_lt_mul_of_pos_left (z_bound h) (spos h),spos h]
  have hp' := add_pos (qpos h) (tpos h)
  linarith only [he,mul_lt_mul_of_pos_right hw hp,mul_le_mul_of_nonneg_left hm hp'.le,
    mul_nonneg hp'.le (qt h).2.2.2.2.2]

#print axioms interpolate
#print axioms same_impossible
end Colouring.Continuum.ZPlateau
