module

public import StrictMatchRows

@[expose] public section


/-! K07. Height conditions force the vanishing trace on every free strip. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r)
include a
lemma near_edge (hl:(l:ℝ)+(q g-t g)<coreF g r) : cEdge g r<σ l := by
  change (cEdge g r:ℝ)<1-(l:ℝ)
  rw [a.edge]
  unfold coreF at hl
  linarith only [hl,show t g≤q g from a.pins.order.le]

theorem force_tail (hu:coreD g/coreK g r<0.30) (he:WeightedLayer.total g ≤ coreD g*(coreK g r-coreD g))
    (hl:max (coreD g) (coreK g r/8+2*coreD g/5)<coreF g r-l)
    (hs:0<billTrace g r l-basePrice g r (σ l)) : Tail g 0 l := by
  obtain ⟨hl,hh⟩:=max_lt_iff.mp hl
  have hw:=near_edge (l:=l) a (by linarith only [show q g-t g<coreF g r-l from hl])
  have hw':riseH g r l=coreF g r-l := by
    rw [riseH,a.edge,unitInterval.coe_symm_eq,coreF];ring
  rw [←hw'] at hl hh
  have hp := a.positive
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hw)).trans_eq (span_id a l)
  have hv := beta_range a hw
  have hd : 0 ≤ coreD g := sub_nonneg.mpr a.pins.order.le
  have h₁ : α g l = coreK g r+riseH g r l-rows g l := by rw [α,span_id a]
  have h₂ : coreK g r+riseH g r l-β g l = cols g l := by rw [β,span_id a,sub_sub_cancel]
  have hcap:=active_corner a hw he hs
  rw [h₁,←h₂] at hcap
  obtain ⟨hh₀,_,hh₁,_⟩:=Large.match_cap hp hd hl hh (by linarith only [hu]) hr hr' hv.1 hv.2 hs hcap
  exact clean_tail a hw (no_rows a hw (by linarith only [hh₀,hd]) (by linarith only [hh₁,h₂]))

#print axioms force_tail

end Colouring.Continuum.Residual.Arms.Step

