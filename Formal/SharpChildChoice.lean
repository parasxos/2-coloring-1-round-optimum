module

public import SharpChildLarge
public import SharpChildBoth

@[expose] public section


/-! W10. The shell inequality and transposed upper inequality together
force one and only one projection to exceed its shifted cut. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}

structure Tests (z f j A B P Q a b:ℝ) : Prop where
  shell : a<S z j → b<S z j → kw z j ≤
    ((S z j-b)*max (a-f) 0+B)/max a f+((S z j-a)*max (b-j) 0+A)/max b j
  caps : f<a → j<b → a≤P ∧ b≤Q
  upper : f<a → j<b → (b-j)*(b+(a-f)-K z f j)≤A

namespace Side
variable {a b:ℝ} (d:Side z c f j A B P Q) (w:Tests z f j A B P Q a b)
include d w
theorem dichotomy : (f<a ∧ b≤j) ∨ (j<b ∧ a≤f) := by
  rcases le_or_gt a f with ha|ha
  · rcases le_or_gt b j with hb|hb
    · have h₀ : j<S z j := by have hp:=d.pos;unfold kw at hp;unfold S;linarith only [hp]
      have he := w.shell ((ha.trans d.order).trans_lt h₀) (hb.trans_lt h₀)
      rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb),
        max_eq_right ha,max_eq_right hb,mul_zero,zero_add,mul_zero,zero_add] at he
      linarith only [he,d.errors]
    exact .inr ⟨hb,ha⟩
  rcases le_or_gt b j with hb|hb
  · exact .inl ⟨ha,hb⟩
  obtain ⟨hp,hq⟩ := w.caps ha hb
  have ht := w.upper ha hb
  have hv : b<S z j := by
    by_contra! h
    have hu : kw z j≤b-j := by unfold S at h;unfold kw;linarith only [h]
    have hx : f≤b+(a-f)-K z f j := by unfold S at h;unfold K;linarith only [h,ha]
    linarith only [mul_le_mul hu hx d.fp.le (sub_nonneg.mpr hb.le),ht,d.minimum,d.area,d.gb]
  have hw := w.shell (hp.trans_lt d.psmall) hv
  rw [max_eq_left (sub_nonneg.mpr ha.le),max_eq_left (sub_nonneg.mpr hb.le),
    max_eq_left ha.le,max_eq_left hb.le] at hw
  exfalso
  refine d.only_one (e:=a-f) (l:=b-j)
    ⟨sub_pos.mpr ha,sub_pos.mpr hb,?_,?_,?_,?_⟩
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]
  rwa [add_sub_cancel,add_sub_cancel]

#print axioms dichotomy
end Side
end Colouring.Continuum.Residual.Localize.Child
