module

public import StrictMatchInterval
public import SharpMatchRegion

@[expose] public section


/-! K05. Integrate the capped excess at the actual price of the child. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (d:Selected f) (a:Source g r)
include d a
theorem wide_of : Swap.upper_test g r := by
  intro hd hu hv
  have hp:=a.positive
  have ha:=WeightedLayer.total_nonneg g
  have he:WeightedLayer.total g ≤ gap g*(coreK g r-gap g) := by
    refine ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hv).le.trans_eq ?_
    unfold coreD gap;field_simp
  have hn : 0 ≤ gap g/coreK g r := le_trans (by norm_num) hd
  have hf : 0.0197 ≤ (gap g/coreK g r)^2/4 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.30) hd 2]
  have hL : 0 ≤ Matching.L (gap g/coreK g r) := by unfold Matching.L; positivity
  have hx:cEdge g r≤1:=(cEdge g r).2.2
  have hA:=face_integrable a.pins.state.meas r
  have hB:=price_prim_int g r
  let k := coreK g r*(gap g)^2/4
  have hk : (coreK g r)^3*max 0.0197 ((gap g/coreK g r)^2/4) = k := by
    rw [max_eq_right hf]
    unfold k;field_simp
  have hc:=capped_charge (hA.sub hB) hx hp.le ha hL (k:=k) (by
    filter_upwards [face_trace a.pins.state.meas a.pins.state.alt r] with w hw hw'
    obtain ⟨hl,hh⟩:=trace_bound (l:=σ w) a (by simpa only [unitInterval.symm_symm] using hw')
      ((by norm_num : (0.19:ℝ)≤0.30).trans hd) (hu.le.trans (by norm_num)) he
    rw [hk,riseH,unitInterval.symm_symm] at hl
    rw [unitInterval.symm_symm] at hh
    change facePrice g r w-basePrice g r w ≤ _ ∧ (_ → facePrice g r w-basePrice g r w ≤ _)
    rw [hw]
    exact ⟨by linarith only [hl],fun h => sub_le_iff_le_add'.mpr (hh h)⟩)
  change (∫ x in Ioo (cEdge g r) 1, facePrice g r x-basePrice g r x) ≤
    (1-(cEdge g r:ℝ))*k+(coreK g r)^2*Matching.C (gap g/coreK g r)*WeightedLayer.total g at hc
  rw [a.edge] at hc
  unfold wide AtPrice
  rw [interval_total a hx,show ((1:I):ℝ)=1 from rfl]
  unfold k gap at hc
  unfold coreF coreD
  have hs:=interval_scale a d
  unfold coreD at hs
  dsimp only
  linarith only [hc,hs]

#print axioms wide_of

end Colouring.Continuum.Residual.Arms.Step

