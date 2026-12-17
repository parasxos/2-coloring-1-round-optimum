module

public import SharpKernelScalar

@[expose] public section


/-! A05. Coarse localization under failure, without an interval
cover. Retaining the lower bound on B improves the gap inequality
to D ≤ A/u + (1+D/u)V. -/

namespace Colouring.Sharp

structure Spike (t b w z u A B C D L V : ℝ) : Prop where
  budget : ScalarTail w z u (A/u) (B/u) C D L
  wt : w = t+b
  zt : z = t+D-b
  tp : 0.251 < t
  bp : 0 < b
  Ap : 0 ≤ A
  Bp : 0 ≤ B
  cap : B ≤ t*V
  top : u*b ≤ u*D+B-A
  vp : 0 ≤ V
  vu : V < 0.008
  vh : V < D/2
  vm : V ≤ 4*C*L/(z-L)^2
  length : L*(u-0.008) ≤ A
  failB : u*b ≤ (1-t)*V
  failD : u*D ≤ A + (u+D)*V

namespace Spike

variable {t b w z u A B C D L V : ℝ} (h : Spike t b w z u A B C D L V)
include h

theorem up : 0 < u := lt_trans (by norm_num) h.budget.ulo
theorem zp : 0 < z := lt_trans (by norm_num) h.budget.zlo
theorem wp : 0 < w := lt_trans (by norm_num) h.budget.wlo
theorem gp : 0 < 3*w-1 := by linarith only [h.budget.wlo]
theorem total : u=1-2*t-D := by linarith only [h.budget.total,h.wt,h.zt]
theorem mark : L ≤ 1.033*(A/u) := by
  rw [← mul_div_assoc,le_div_iff₀ h.up]
  have he : u ≤ 1.033*(u-0.008) := by linarith only [h.budget.ulo]
  linarith only [h.length,mul_le_mul_of_nonneg_left he h.budget.length]
theorem length_cap : L ≤ 0.048*z := by
  linarith only [h.mark,h.budget.small,h.zp]

theorem V_cap : V*z ≤ 4.56*(3*w-1)*A := by
  have hx : 0.952*z ≤ z-L := by linarith only [h.length_cap]
  have hz : 0 < z-L := lt_of_lt_of_le (mul_pos (by norm_num) h.zp) hx
  have hl := (le_div_iff₀ (sq_pos_of_pos hz)).mp h.vm
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) h.zp.le) hx 2)
    h.vp
  have hm : L*u ≤ 1.033*A := by
    have hh := h.mark
    rw [← mul_div_assoc] at hh
    exact (le_div_iff₀ h.up).mp hh
  apply le_of_mul_le_mul_right _ h.zp
  linarith only [hl,he,mul_le_mul_of_nonneg_right h.budget.cost h.budget.length,
    mul_le_mul_of_nonneg_left hm (mul_nonneg h.gp.le h.zp.le),
    mul_nonneg (mul_nonneg h.gp.le h.zp.le) h.Ap]

theorem V_small : V ≤ 0.21*(3*w-1)*u := by
  apply le_of_mul_le_mul_right _ h.zp
  linarith only [h.V_cap,mul_le_mul_of_nonneg_left ((div_le_iff₀ h.up).mp h.budget.small) h.gp.le,
    mul_pos (mul_pos h.gp h.zp) h.up]

theorem t_lower : 1/3 < t := by
  have hb : b ≤ 0.16*(3*w-1) := by
    apply le_of_mul_le_mul_left _ h.up
    linarith only [h.failB,mul_le_mul_of_nonneg_right h.tp.le h.vp,h.V_small,mul_pos h.gp h.up]
  linarith only [hb,h.budget.wlo,h.wt]

private lemma affine : A/u ≤ 0.07-0.1574*w ∧ A/z ≤ 0.07-0.1574*w := by
  have h₀ : A/u*u = A := div_mul_cancel₀ _ h.up.ne'
  have h₁ : 0.03536 ≤ w*(u*z-A) := by
    linarith only [h.budget.budgetA,congrArg (w*·) h₀]
  constructor
  · have hh := spike_tangent h.wp h.up (c:=0.03536/0.31^2) (d:=0.31)
      (by norm_num) (by norm_num)
    have he := (div_le_iff₀ (mul_pos h.wp h.up)).mpr
      (h.budget.budgetA.trans_eq (mul_comm _ _))
    norm_num at hh
    linarith only [hh,he,h.budget.total,h.wp]
  have hh := spike_tangent h.wp h.zp (c:=0.03536/0.31^2) (d:=0.31)
    (by norm_num) (by norm_num)
  have he : 0.03536/(w*z) ≤ u-A/z := by
    rw [div_le_iff₀ (mul_pos h.wp h.zp),sub_mul,show A/z*(w*z) = w*A by
      field_simp [h.zp.ne']]
    linarith only [h₁]
  norm_num at hh
  linarith only [hh,he,h.budget.total,h.wp]

theorem D_basic : D ≤ A/u+1.12*V := by
  have hd : D ≤ 0.12*u := by
    have ha := (div_le_iff₀ h.up).mp h.budget.small
    have hv := mul_le_mul_of_nonneg_left h.vu.le (add_pos h.up h.budget.gap).le
    apply le_of_mul_le_mul_left _ h.up
    linarith only [ha,hv,h.failD,mul_le_mul_of_nonneg_right h.budget.whi.le h.up.le,
      mul_le_mul_of_nonneg_right h.budget.wlo.le h.up.le,mul_le_mul_of_nonneg_right h.budget.ulo.le
        h.budget.gap.le,congrArg (·*u) h.budget.total,
      mul_nonneg (sub_nonneg.mpr h.budget.ulo.le) h.up.le,h.up]
  apply le_of_mul_le_mul_left _ h.up
  rw [mul_add,mul_div_cancel₀ _ h.up.ne']
  linarith only [h.failD,mul_le_mul_of_nonneg_right hd h.vp]

theorem D_cap : D < 0.02 := by
  have he : V ≤ 4.56*(3*w-1)*(0.07-0.1574*w) := by
    have hh := (div_le_iff₀ h.zp).mp h.affine.2
    apply le_of_mul_le_mul_right _ h.zp
    linarith only [h.V_cap,mul_le_mul_of_nonneg_left hh h.gp.le]
  linarith only [h.D_basic,h.affine.1,he,sq_nonneg (w-0.3563),h.budget.wlo,h.budget.whi]

theorem q_upper : t+D < 0.38 := by
  rcases le_or_gt 0.26 u with hu|hu
  · linarith only [h.total,hu,h.D_cap]
  have hh : w*z*u ≤ 0.035594 := by
    have he : w*z*u ≤ u*(1-u)^2/4 := by
      rw [show 1-u=w+z by linarith only [h.budget.total]]
      linarith only [mul_nonneg h.up.le (sq_nonneg (w-z))]
    have hp : 0 ≤ 1-2*(0.26+u)+(0.26^2+0.26*u+u^2) := by
      linarith only [hu,h.budget.ulo,sq_nonneg (u-0.254)]
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu.le) hp]
  have ha : w*A ≤ 0.000234 := by
    linarith only [h.budget.budgetA,hh,congrArg (w*·) (div_mul_cancel₀ A h.up.ne')]
  have ha' : A ≤ 0.000702 := by
    linarith only [ha,mul_le_mul_of_nonneg_right h.budget.wlo.le h.Ap]
  have hv : V ≤ 0.0033 := by
    linarith only [h.V_cap,mul_le_mul_of_nonneg_right h.budget.whi.le h.Ap,
      mul_le_mul_of_nonneg_left h.budget.zlo.le h.vp,ha']
  have hu' : A/u ≤ 0.003 := (div_le_iff₀ h.up).mpr (by linarith only [ha',h.budget.ulo])
  linarith only [h.total,h.D_basic,hv,hu',h.budget.ulo]

#print axioms t_lower
#print axioms D_cap
#print axioms q_upper
end Spike
end Colouring.Sharp
