module

public import SharpCubicScale
public import SharpCubicArms
public import SharpEulerData
public import TreeCubicCaps
public import StrictSpacing

@[expose] public section


/-! R11 and R12. Derive the normalized hypotheses from a stopping
prefix, including the two arm bounds before any Euler cost estimates. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large

section
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem cubic_inputs : Cubic.Inputs (1/u g) (Large.gap g/u g)
    (bCut f/u g) Sharp.κ₀ (height g l/u g) n := by
  have hp := upos a.term.sel
  have hk : Sharp.κ₀=(t g+bCut f)*(u g*(q g-bCut f)) := by
    rw [OneFlat.kappa a b,c.pure,sub_zero,a.t_eq,a.q_eq,a.u_eq]
  have hu : u g=1-q g-t g := rfl
  have hw : height g l = t g - (l:ℝ) := by change 1-(l:ℝ)-(1-t g) = _;ring
  have hz : 0<Large.gap g := lt_trans (show 0<bCut f from a.active.bpos) c.width
  obtain ⟨hl,hh⟩ := u_range a
  obtain ⟨hc,he⟩ := spacing a b c
  refine ⟨c.count,?_,?_,?_,?_,?_,div_pos hz hp,?_,div_pos a.active.bpos hp,div_pos c.pos hp,
    lt_trans (by norm_num) sharper,Cubic.kappa_norm hp hu hk,
    Cubic.binary_floor hp (by linarith only [hh]) hu hk,?_,?_⟩
  · rw [hw,Large.gap]
    field_simp
    linarith only [hu,c.depth]
  · field_simp
    linarith only [hc]
  · field_simp
    linarith only [he]
  · exact (le_div_iff₀ hp).mpr (by linarith only [hh])
  · exact (div_le_iff₀ hp).mpr (by linarith only [hl])
  · exact (div_le_iff₀ hp).mpr (by linarith only [c.ratio])
  · rw [hw,Large.gap]
    apply nonpos_of_mul_nonpos_right _ (pow_pos hp 4)
    rw [Cubic.equality hp hu hk]
    exact interval a b c
  field_simp
  have ht := c.floor
  unfold target at ht
  linarith only [ht,c.cube]

end
variable {n:ℕ}
namespace Cubic.Inputs
variable {N z e κ h α β:ℝ} (a : Inputs N z e κ h n)
include a

lemma ranges (hh:h≤0.068) : ∃ s, Euler.Region z h s ∧ s*z^2 ≤ e*(z-e) := by
  have v := a.cutoffs hh
  have hf : 0.168*z^2 ≤ e*(z-e) := by linarith only [a.payment hh,sq_nonneg z]
  rcases le_total z 0.090 with h₁|h₁
  · exact ⟨_,.inl ⟨v.zmin.le,h₁,(v.first h₁).le,hh,rfl⟩,a.extra hh (by linarith only [h₁])⟩
  rcases le_total z 0.096 with h₂|h₂
  · exact ⟨_,.inr (.inl ⟨h₁,h₂,(v.second h₂).le,hh,rfl⟩),a.extra hh h₂⟩
  rcases le_total z 0.104 with h₃|h₃
  · exact ⟨_,.inr (.inr (.inl ⟨h₂,h₃,(v.third h₃).le,hh,rfl⟩)),hf⟩
  rcases le_total z 0.116 with h₄|h₄
  · exact ⟨_,.inr (.inr (.inr (.inl ⟨h₃,h₄,(v.fifth h₄).le,hh,rfl⟩))),hf⟩
  exact ⟨_,.inr (.inr (.inr (.inr (.inl ⟨h₄,v.zmax.le,v.seventh.le,hh,rfl⟩)))),hf⟩

theorem ready (ha:h<α) (hb:h+z<β) (ht:α+β<1)
    (hc:0.068≤h → h+z≤α) (hm:h*(h+z)+e*(z-e) ≤ (α-h)*(β-h-z)*(1-α-β))
    (hr:h≤0.068 ∨ 0.096≤z) :
    h+z ≤ α ∧ 2*z ≤ β ∧ (3.90-N)*z*(1+z)/16 ≤ 4*(Q N z e-Q₀) ∧
    ∃ s, Euler.Region z h s ∧ s*z^2 ≤ e*(z-e) := by
  rcases le_or_gt h 0.068 with hh|hh
  · obtain ⟨h₁,h₂⟩ := a.arms hh ha hb hm
    have hu := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (a.large_parent hh).le)
      (mul_nonneg a.zp.le (add_nonneg zero_le_one a.zp.le))
    exact ⟨h₁,h₂,by linarith only [hu,a.floor],a.ranges hh⟩
  have hz := hr.resolve_left hh.not_ge
  have hh := hh.le
  obtain ⟨hz',hh',hs,he,hq⟩ := a.euler_caps hh hz (hc hh) hb ht hm
  exact ⟨hc hh,he,hq,_,.inr (.inr (.inr (.inr (.inr ⟨hz,hz',hh,hh',rfl⟩)))),hs⟩

#print axioms ready
end Cubic.Inputs
end Colouring.Continuum.Residual
