module

public import GapBox

@[expose] public section


/-! A02. Two rational tests without an external solver. -/
noncomputable section
namespace Colouring.SmallGap
variable {q t u w A B x v b : ℝ}

theorem tests (a : Frame q t u ((q+t)/2) v B A b) (h : Window q t u w A B 1)
    (hl : curvature t*(max (v-w) 0)^2 ≤ bill q t u w A B 1) :
    0.365 < t ∧ q < 0.375 ∧ A+B < 0.0013 := by
  let x := v-(q+t)/2
  have he : A+B ≤ 0.2375*x-2.4*x^2 := a.area
  have hq : q < 0.375 := by linarith only [a.close,a.below,a.vh]
  have hD := pow_le_pow_left₀ h.dp a.close 2
  have h₁ : x < 0.01 := by
    by_contra! hx
    refine exclude_box (x:=x) (δ:=0.3) (α:=2.5) (β:=0.56) (μ:=0.136) (ρ:=0.086)
      (L:=0.2375) (c:=0.112) h rfl (by linarith) (by linarith only [a.close,hx])
      (by norm_num) (by norm_num) (first h.low.le) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [he,sq_nonneg x]) (by norm_num)
      (h.coarse ?_ ?_ ?_ ?_) hl
    · have h₁ : q/u ≤ 1.48 := (div_le_iff₀ h.up).mpr (by linarith only [hq,a.up])
      have h₂ : (q-t)/t ≤ 0.011 := (div_le_iff₀ h.tp).mpr (by linarith only [a.close,h.low])
      linarith only [h₁,h₂]
    · have h₁ : q^2/u ≤ 0.554 := (div_le_iff₀ h.up).mpr
        (by linarith only [pow_le_pow_left₀ h.qp.le hq.le 2,a.up])
      have h₂ : q*(q-t)/t ≤ 0.004 := (div_le_iff₀ h.tp).mpr
        (by linarith only [mul_le_mul hq.le a.close h.dp (by norm_num),h.low])
      linarith only [h₁,h₂]
    · exact max_le (by linarith only [h.low]) (by norm_num)
    · have hk : (1-2*t)^2 ≤ 0.424^2 := pow_le_pow_left₀
        (by linarith only [h.left,h.right,hq]) (by linarith only [h.low]) 2
      linarith only [hk,hq,hD,pow_le_pow_left₀ h.qp.le hq.le 2]
  have ht : 0.36 < t := by unfold x at h₁; linarith only [a.vl,h₁,a.close]
  have h₂ : x < 0.0058 := by
    by_contra! hx
    have hu : 0.2662 < u := by unfold x at hx; linarith only [hx,a.vh,a.length]
    have hq' : q < 0.3684 := by unfold x at hx; linarith only [hx,a.vh,a.close]
    refine exclude_box (x:=x) (δ:=15/29) (α:=2.4) (β:=0.515) (μ:=0) (ρ:=0.069)
      (L:=0.22358) (c:=0.16) h rfl (by linarith) (by linarith only [a.close,hx])
      (by norm_num) (by norm_num) (second ht.le) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [he,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]) (by norm_num) (h.coarse ?_ ?_ ?_ ?_) hl
    · have h₁ : q/u ≤ 1.385 := (div_le_iff₀ h.up).mpr (by linarith only [hq',hu])
      have h₂ : (q-t)/t ≤ 0.009 := (div_le_iff₀ h.tp).mpr (by linarith only [a.close,ht])
      linarith only [h₁,h₂]
    · have h₁ : q^2/u ≤ 0.51 := (div_le_iff₀ h.up).mpr
        (by linarith only [pow_le_pow_left₀ h.qp.le hq'.le 2,hu])
      have h₂ : q*(q-t)/t ≤ 0.0032 := (div_le_iff₀ h.tp).mpr
        (by linarith only [mul_le_mul hq'.le a.close h.dp (by norm_num),ht])
      linarith only [h₁,h₂]
    · exact max_le (by linarith only [ht]) (by norm_num)
    · have hk : (1-2*t)^2 ≤ 0.28^2 := pow_le_pow_left₀
        (by linarith only [h.left,h.right,hq]) (by linarith only [ht]) 2
      linarith only [hk,hD,pow_le_pow_left₀ h.qp.le hq'.le 2]
  exact ⟨by unfold x at h₂; linarith only [a.vl,h₂,a.close],hq,
    by linarith only [he,h₂,sq_nonneg (x-0.0058)]⟩

#print axioms tests
end Colouring.SmallGap
