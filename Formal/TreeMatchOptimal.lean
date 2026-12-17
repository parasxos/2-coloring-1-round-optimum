module

public import TreeMatchOffer

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Layer
open ResetData PairStep
open Hessian (N D)
open Strip.Layer (extendRule)
variable {Y Z J:Set I} {m u : I}

variable (a:Source g r) (c:Fresh g h r l p) (o:Stable g r) (t:Layer g h r l β)

/-! K07. Lift the exact simultaneous gain at price 1-r. The missing
end-pair interaction is zero by the unchanged zero column. -/

include a c o t
theorem optimal :
    Measurable (extendRule g h l β) ∧ WeightedLayer.Guard g (extendRule g h l β) ∧
    WeightedLayer.value (extendRule g h l β) r=WeightedLayer.value g r := by
  let Y:=Ioo (σ β) (σ l)
  let Z:=Ioo (lowerCut g) (σ β)
  let U:=allAbove (σ l)
  let V:=addAbove (endT g)
  let τ:=2-2*(1-(r:ℝ))
  have my:MeasurableSet Y:=measurableSet_Ioo
  have mz:MeasurableSet Z:=measurableSet_Ioo
  have mu:Measurable U:=ResetData.all_meas _
  have mv:Measurable V:=ResetData.add_meas _
  have hq:=a.qedge.trans (t.gap a)
  have hw:=unitInterval.symm_lt_symm.mpr t.wider
  have hg:WeightedLayer.Guard g (patch (Y ×ˢ Z) h U V):=
    guard_high a c (fun _ hx=>⟨hq.trans hx.1.1,hx.2.1⟩)
  have hm:=patch_meas (my.prod mz) c.meas mu mv
  have hh:extendRule g h l β=patch (Y ×ˢ Z) h U V:=by
    unfold U V
    rw [decide_all,decide_add]
    rfl
  rw [hh]
  refine ⟨hm,hg,le_antisymm (o.best _ hm hg) ?_⟩
  have hv : ∀ᵐ v:T,v.1 ∈ Y → v.2.1 ∈ Z → v.2.2 ∈ Y → V v=h v := by
    filter_upwards [t.cube] with v hv h₁ h₂ h₃
    have hu:=hv ⟨hq.trans h₁.1,h₁.2⟩ ⟨h₂.1,h₂.2.trans hw⟩ h₃
    have hz : endT g<v.2.2:=(a.pins.order.trans hq).trans h₃.1
    unfold V
    rw [decide_add,hu]
    exact decide_eq_true hz
  have hs: Disjoint Y Z:=disjoint_left.mpr fun _ hy hz=>hy.1.not_gt hz.2
  have ht:=patch_value τ c.meas mu mv my mz hs hv
  have hx:0≤∫ v in Y ×ˢ Z, PairStep.gain τ h U V v:=
    setIntegral_nonneg_ae (my.prod mz) ((possible a c o t).mono fun _ hv h=>hv h.1 h.2)
  unfold τ at ht hx
  rw [tilted c.meas,tilted hm,c.value] at ht
  linarith only [ht,hx]

#print axioms optimal
end Layer
end Colouring.Continuum.Residual.Arms.Step
