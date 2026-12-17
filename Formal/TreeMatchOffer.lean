module

public import TreeMatchColumns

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

/-! K07. Simultaneous ordered replacement on the full product of
the new strip and the unvisited ranks. -/

include a c o t
lemma possible :
    ∀ᵐ v:Pair, v.1 ∈ Ioo (σ β) (σ l) → v.2 ∈ Ioo (lowerCut g) (σ β) →
      0 ≤ PairStep.gain (2-2*(1-(r:ℝ))) h (allAbove (σ l)) (addAbove (endT g)) v := by
  let Y:=Ioo (σ β) (σ l)
  let Z:=Ioo (lowerCut g) (σ β)
  let τ:=2-2*(1-(r:ℝ))
  have my:MeasurableSet Y:=measurableSet_Ioo
  have mz:MeasurableSet Z:=measurableSet_Ioo
  have pm : MeasurableSet {v:Pair | v.1 ∈ Y → v.2 ∈ Z →
      0 ≤ PairStep.gain τ h (allAbove (σ l)) (addAbove (endT g)) v} := by
    simp only [imp_iff_not_or]
    exact (my.preimage measurable_fst).compl.union
      ((mz.preimage measurable_snd).compl.union
        (measurableSet_le measurable_const (gain_meas _ c.meas (ResetData.all_meas _) (add_meas _))))
  have hh:=conditions a c t
  obtain ⟨n,hn⟩:=common a c t
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae pm]
  filter_upwards [hn,ae_fwd hh] with i hi hi'
  have he:=offers a c o (fun v=>inc h i v.2) (fun v=>outSet h i v.2)
    ((event_meas c.meas).preimage (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst.snd)))
    ((event_meas c.meas).preimage (measurable_const.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  filter_upwards [hi',t.approach,costs a c t,ae_rev he,ae_rev hh] with j hj ha hd hj' hj'' hy hz
  unfold τ
  rw [allAbove,addAbove,gain_offer c.meas r (fun _=>Ioi (σ l)) (fun _=>Ioi (endT g)) (measurableSet_Ioi.preimage measurable_snd)
    (measurableSet_Ioi.preimage measurable_snd)]
  have h₀:=(hj hy hz).1
  by_contra! h'
  have he₀:0<bid h r i j-offer h r i j (Ioi (σ l)) (Ioi (endT g)):=sub_pos.mpr (sub_neg.mp h')
  obtain ⟨y,hy',⟨h₁,h₂,h₃⟩,h₄⟩:=ha hz _ he₀ _ (hj'.and (hj''.and hn))
  have h₅ : ∀ᵐ x, x ∈ Strip.J g l → N h x i=N h x y := by
    filter_upwards [hi hy,h₃ hy'] with x hx hx' hJ
    exact (hx hJ).trans (hx' hJ).symm
  have h₆:=approximate_weighted c.meas (h₂ hy' hz).1 (h₂ hy' hz).2 (hd hz)
  have h₇:=transfer (u:=endT g) (r:=r) c.meas h₀ h₅
  have h₈:offer h r y j (inc h i j) (outSet h i j)≤bid h r y j :=
    h₁ ((a.qedge.trans (t.gap a)).trans hy'.1) hz.1
  change _ ≤ offer h r y j (Ioi (σ l)) (Ioi (endT g))-bid h r y j at h₆
  linarith only [h₄,h₆,h₇,h₈]

#print axioms possible
end Layer
end Colouring.Continuum.Residual.Arms.Step
