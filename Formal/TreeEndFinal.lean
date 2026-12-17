module

public import TreeCommon
public import TreeEndPeak
public import TreeKernelQuad

@[expose] public section


/-! P13 and P14. The endpoint deletion bound is proved first for the
actual terminal length, including the case in which it is strictly
smaller than b. This makes a separate shell-deletion expansion unnecessary. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f : Rule} {e X m : I}

namespace ActiveProjection
variable (a : ActiveProjection f e X m)
include a

theorem narrow : bCut f < t f := by
  by_contra! h
  obtain ⟨hl,hB⟩ := a.full_low h
  obtain ⟨g,b⟩ := a.full_trial h
  have hw := b.bound
  have hc := a.tie_bound a.lowCap
  rw [show (σ m:ℝ) = t f from hl] at hw
  rw [hl] at hc
  exact (a.proj.budgets a.sel).wide_impossible h hB hw
    (hc.trans (mul_le_mul_of_nonneg_left a.proj.j_bound (by norm_num)))

theorem length_eq : 1-(m:ℝ) = bCut f := by
  have h : 1-(m:ℝ) ≤ bCut f := sub_le_sub_left a.above 1
  exact h.eq_or_lt.resolve_right fun he => a.narrow.not_ge
    ((a.short_eq_t he).symm.trans_le he.le)

theorem top_eq : m = highRank (flipOuter f) := by
  have he := a.length_eq
  unfold bCut at he
  apply Subtype.ext
  change (m:ℝ) = upperCut (flipOuter f)
  linarith only [he]

theorem finish : ∃ g s, Endpoint f g e X s m := by
  have ht := a.top_eq
  have hb := a.narrow
  have hc := a.critical ht hb
  by_cases ha : area f ≤ (q f-bCut f)*bCut f
  · have hs : σ m = bRank f := Subtype.ext a.length_eq
    have hr := a.width_zero (by rw [a.length_eq]; exact ha)
    have hL := hc (by rw [← hs]; exact hr)
    have hv := a.common_low le_rfl hr (Eventually.of_forall fun i hi => by
      rw [hL]
      exact a.proj.caps.2 _ (hi.trans_le (show σ m ≤ lowerCut (flipOuter f) from a.low)))
    obtain ⟨g,b⟩ := a.simultaneous a.positive le_rfl hr hv
    exact ⟨g,σ m,b,ht,hb,b.bound,hc,Or.inl a.length_eq,b.quadratic⟩
  have hsmall := (a.proj.budgets a.sel).tiny (lt_of_not_ge ha)
  obtain ⟨g,s,b⟩ := a.any_trial
  exact ⟨g,s,b,ht,hb,b.bound,hc,Or.inr hsmall,b.quadratic⟩

end ActiveProjection

theorem PositiveProjection.endpoint (p : PositiveProjection f e X) (h : Selected f) :
    ∃ g s m, Endpoint f g e X s m := by
  obtain ⟨m,a⟩ := p.estimates h
  obtain ⟨g,s,b⟩ := a.activeProjection.finish
  exact ⟨g,s,m,b⟩

#print axioms PositiveProjection.endpoint
end Colouring.Continuum
