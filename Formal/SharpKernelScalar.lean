module

public import Mathlib

@[expose] public section


/-! P16. Two supporting planes for the reciprocal product replace
the interval tests in joint_low_hessian.py. Their contact coordinates
are rational. All variables are real. -/

namespace Colouring.Sharp

private theorem cubic_sum {x y z c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (_hc : 0 < c) (he : c^3 ≤ x*y*z) : 3*c ≤ x+y+z := by
  by_contra! h
  have ha := mul_nonneg (show 0 ≤ 4*c-x by linarith) (sq_nonneg (x-c))
  have hb := mul_nonneg hx.le (sq_nonneg (y-z))
  have hd := mul_pos hx (mul_pos (show 0 < 3*c-x-y-z by linarith)
    (show 0 < 3*c-x+y+z by linarith))
  linarith only [ha,hb,hd,he]

theorem spike_tangent {x y c d : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hd : 0 < d) :
    0.03536/(c*d)*(3-x/c-y/d) ≤ 0.03536/(x*y) := by
  have he : 1^3 ≤ x/c*(y/d)*(c*d/(x*y)) := by
    field_simp
    exact le_rfl
  have h := cubic_sum (div_pos hx hc) (div_pos hy hd) (by positivity)
    (by norm_num : (0:ℝ) < 1) he
  have hl := mul_le_mul_of_nonneg_left h (show 0 ≤ 0.03536/(c*d) by positivity)
  have he' : 0.03536/(c*d)*(c*d/(x*y)) = 0.03536/(x*y) := by field_simp
  linarith only [hl,he']

structure ScalarTail (w z u A B C D L : ℝ) : Prop where
  wlo : 1/3 < w
  whi : w < 0.419
  zlo : 0.254 < z
  ulo : 0.254 < u
  uhi : u < 0.42
  total : w+z+u=1
  gap : 0 < D
  top : w-z ≤ D + 2*B
  budgetA : 0.03536 ≤ w*u*(z-A)
  budgetB : 0.03536 ≤ z*u*(w-0.88*B)
  small : A ≤ 0.046*z
  cost : C ≤ (3*w-1)*z*u
  length : 0 ≤ L
  band : L ≤ D
  mark : L ≤ 1.246*A

namespace ScalarTail
variable {w z u A B C D L : ℝ} (h : ScalarTail w z u A B C D L)
include h

theorem clip : 2*(0.942*z)*w ≥ (0.942*z)^2+4*C := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hu : 0 < u := by linarith only [h.ulo]
  have hh : 0.942^2*z + 4*(3*w-1)*u ≤ 2*0.942*w := by
    rw [show z = 1-u-w by linarith only [h.total]]
    have he := mul_nonneg (sub_nonneg.mpr h.wlo.le) (sub_nonneg.mpr h.uhi.le)
    linarith only [he,h.ulo,h.uhi,h.wlo,h.whi]
  linarith only [mul_le_mul_of_nonneg_right hh hz.le,h.cost]

theorem absolute : 4*C*L < 0.008*(0.942*z)^2 := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hu : 0 < u := by linarith only [h.ulo]
  have hw : 0 < w := by linarith only [h.wlo]
  have hk := spike_tangent hw hz (c:=0.03536/0.305^2) (d:=0.305) (by norm_num) (by norm_num)
  have hk' : 0.03536/(w*z) ≤ u-u*A/z := by
    rw [div_le_iff₀ (by positivity),sub_mul,show u*A/z*(w*z) = w*u*A by field_simp]
    linarith only [h.budgetA]
  have hp : u*L ≤ z*(1.246*(0.085-0.1976*w)) := by
    have hh : u*A/z ≤ 0.085-0.1976*w := by
      norm_num at hk
      linarith only [hk,hk',h.total,hw]
    linarith only [(div_le_iff₀ hz).mp hh,mul_le_mul_of_nonneg_left h.mark hu.le]
  have hq : 4*(3*w-1)*(1.246*(0.085-0.1976*w)) < 0.008*0.942^2 := by
    linarith only [sq_nonneg (w-0.38175),h.wlo,h.whi]
  have hs : 0 ≤ (3*w-1)*z := mul_nonneg (by linarith only [h.wlo]) hz.le
  linarith only [mul_le_mul_of_nonneg_right h.cost h.length,mul_le_mul_of_nonneg_left hp hs,
    mul_lt_mul_of_pos_right hq (sq_pos_of_pos hz)]

theorem relative (hd : D ≤ 0.016) : 8*C < (0.942*z)^2 := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hu : 0 < u := by linarith only [h.ulo]
  have hk := spike_tangent hz hu (c:=0.338) (d:=0.285) (by norm_num) (by norm_num)
  have hp : u ≤ 1.8143-4.058*w := by
    have ht := (div_le_iff₀ (mul_pos hz hu)).mpr (h.budgetB.trans_eq (mul_comm _ _))
    norm_num at hk
    linarith only [hk,ht,h.top,hd,h.total,h.wlo]
  have hq : 8*(3*w-1)*u < 0.942^2*z := by
    have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*(3*w-1)+0.942^2 by
      linarith only [h.wlo])
    linarith only [he,h.total,sq_nonneg (w-0.37627),h.wlo,h.whi]
  linarith only [h.cost,mul_lt_mul_of_pos_right hq hz]

theorem drop {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (he : max ((z-L)*v+w*r) 0 ^ 2 ≤ 4*C*(r*v+L*v)) :
    r+v < 0.008 ∧ r+v < D/2 := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hw : 0 < w := by linarith only [h.wlo]
  have hh : 0.942*z ≤ z-L := by linarith only [h.mark,h.small,hz]
  have hp : (0.942*z*v+w*r)^2 ≤ 4*C*(r*v+L*v) := by
    refine le_trans ?_ he
    exact pow_le_pow_left₀ (by positivity)
      ((add_le_add (mul_le_mul_of_nonneg_right hh hv) le_rfl).trans (le_max_left _ _)) 2
  rcases hv.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero,mul_zero,mul_zero,zero_add,add_zero,mul_zero] at hp
    have hr₀ := (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _)))).resolve_left hw.ne'
    rw [hr₀,← h₀,add_zero]
    exact ⟨by norm_num,half_pos h.gap⟩
  have h₁ : (0.942*z)^2*(r+v) ≤ 4*C*L := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [hp,mul_le_mul_of_nonneg_right h.clip (mul_nonneg hr hv),sq_nonneg (w*r)]
  have h₂ : r+v < 0.008 := lt_of_mul_lt_mul_left
    (by linarith only [h₁,h.absolute] : (0.942*z)^2*(r+v)<(0.942*z)^2*0.008) (sq_nonneg _)
  refine ⟨h₂,?_⟩
  rcases le_or_gt D 0.016 with hd|hd
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (0.942*z))
    linarith only [h₁,mul_lt_mul_of_pos_right (h.relative hd) h.gap,
      mul_le_mul_of_nonneg_left h.band (sq_nonneg (0.942*z)),
      mul_le_mul_of_nonneg_right (h.relative hd).le h.length,
      mul_le_mul_of_nonneg_left h.band (show 0 ≤ C by
        by_contra! h'
        have hh' := mul_nonpos_of_nonpos_of_nonneg (show 4*C ≤ 0 by linarith only [h'])
          (show 0 ≤ r*v+L*v by exact add_nonneg (mul_nonneg hr hv) (mul_nonneg h.length hv))
        linarith only [hp,hh',sq_pos_of_pos (show 0 < 0.942*z*v+w*r by positivity)])]
  linarith only [h₂,hd]

#print axioms drop
end ScalarTail
end Colouring.Sharp

namespace Colouring.Sharp.ScalarTail

variable {w z u A B C D L : ℝ} (h : ScalarTail w z u A B C D L)
include h

theorem upper (hC : 0 ≤ C) :
    4*C*L/(0.942*z)^2 < min 0.008 (D/2) := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hp := sq_pos_of_pos (show 0 < 0.942*z by positivity)
  have he := (div_lt_iff₀ hp).mpr h.absolute
  refine lt_min he ?_
  rcases le_or_gt D 0.016 with hd|hd
  · rw [div_lt_iff₀ hp]
    linarith only [mul_lt_mul_of_pos_right (h.relative hd) h.gap,
      mul_le_mul_of_nonneg_left h.band hC]
  linarith only [he,hd]

theorem upper_sum {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (he : max ((z-L)*v+w*r) 0 ^ 2 ≤ 4*C*(r*v+L*v)) :
    r+v ≤ 4*C*L/(0.942*z)^2 ∧ v ≤ 4*C*L/(z-L)^2 := by
  have hz : 0 < z := by linarith only [h.zlo]
  have hw : 0 < w := by linarith only [h.wlo]
  have hh : 0.942*z ≤ z-L := by linarith only [h.mark,h.small,hz]
  have hx : 0 < z-L := lt_of_lt_of_le (by positivity) hh
  rw [max_eq_left (by positivity)] at he
  rcases hv.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero,mul_zero,mul_zero,zero_add,add_zero,mul_zero] at he
    have hr₀ := (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))).resolve_left hw.ne'
    rw [hr₀,← h₀,add_zero]
    have hl := h.length
    constructor <;> positivity
  constructor
  · have hp := (pow_le_pow_left₀ (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_right hh hv) (le_refl (w*r))) 2).trans he
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ h₀
    linarith only [hp,mul_le_mul_of_nonneg_right h.clip (mul_nonneg hr hv),sq_nonneg (w*r)]
  rw [le_div_iff₀ (sq_pos_of_pos hx)]
  apply le_of_mul_le_mul_right _ h₀
  have h₁ : 4*C ≤ 2*(z-L)*w := by
    linarith only [h.clip,mul_le_mul_of_nonneg_right hh hw.le,sq_nonneg (0.942*z)]
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hr hv),sq_nonneg (w*r)]

end Colouring.Sharp.ScalarTail
