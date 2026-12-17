module

public import TreeStripPrice
public import TreeStripPin
public import StrictResetApply

@[expose] public section


/-! A09. The new layer meets the full ordered response hypotheses.
No monotonicity of the rule after earlier replacements is assumed. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Layer
variable (c : Layer f g h l β) (b : Prefix f g h l p) (a : Endpoint f g e X s m)

def extendRule (g h : Rule) (l β : I) := ResetData.rule h (Ioo (σ β) (σ l))
  (Ioo (lowerCut g) (σ β)) (σ l) (lowerCut (flipOuter g))

include c b a

theorem data :
    ResetData h (Ioo (σ β) (σ l)) (Ioo (lowerCut g) (σ β)) (Ioo (lowerCut g) (σ l))
      (σ l) (lowerCut (flipOuter g)) := by
  have hw := unitInterval.symm_lt_symm.mpr c.wider
  have hβ : σ (firstLow f) < σ β := unitInterval.symm_lt_symm.mpr c.low
  refine ⟨b.meas,b.opt,measurableSet_Ioo,measurableSet_Ioo,disjoint_left.mpr
    (fun _ hx hy => hx.1.not_gt hy.2),?_,?_,?_,?_,c.approach⟩
  · filter_upwards [c.cube] with v hv hi hj hk
    exact iff_of_true (hv ⟨(c.gap a).trans hi.1,hi.2⟩ ⟨hj.1,hj.2.trans hw⟩ hk)
      (((order a).trans (c.gap a)).trans hk.1)
  · have hm : MeasurePreserving (Prod.swap : Pair × I → T) volume volume :=
      Measure.measurePreserving_swap
    have hu := hm.quasiMeasurePreserving.ae ((b.upper_pin a).and (b.lower_pin a))
    have hv := (show MeasurePreserving (fun v : Pair × I => (v.1.1,v.1.2,v.2)) volume volume from
      volume_preserving_prodAssoc).quasiMeasurePreserving.ae (b.low_out a)
    rw [Measure.volume_eq_prod] at hu hv
    filter_upwards [Measure.ae_ae_of_ae_prod hu,Measure.ae_ae_of_ae_prod hv]
      with r hr hs hi hj
    constructor
    · filter_upwards [hr,volume.ae_ne (lowerCut g),volume.ae_ne (σ l)] with x hx hq hl
      refine ⟨fun h' => hx.1 h' ((c.gap a).trans hi.1) hi.2 hj.1,fun hb => ?_⟩
      rcases lt_or_gt_of_ne hl with h'|h'
      · exact .inr ⟨lt_of_le_of_ne (le_of_not_gt (fun hm => hx.2 hm (hβ.trans hi.1) hb))
          hq.symm,h'⟩
      exact .inl h'
    filter_upwards [hs,volume.ae_ne (lowerCut (flipOuter g))] with z hz hn hb
    have he : t g+vm f < (r.2:ℝ) := (less_cut a).trans hj.1
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => hz he h' hb)) hn.symm
  · refine ⟨fun x => volume.real {z : I | lowerCut g < z ∨ x < upperTrace g z},?_⟩
    have he := (show MeasurePreserving (Prod.swap : Pair → Pair) volume volume from
      Measure.measurePreserving_swap).quasiMeasurePreserving.ae (c.price b a)
    rw [Measure.volume_eq_prod] at he
    filter_upwards [Measure.ae_ae_of_ae_prod he] with i hi hx
    filter_upwards [hi] with x hx' hm
    exact hx' hm hx
  have he := b.out_flat a
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with j hj _
  filter_upwards [hj] with z hz hx
  exact (hz hx).trans (sub_le_sub_left (show (l:ℝ) ≤ firstLow f from b.flat) _)

theorem optimal : Measurable (extendRule g h l β) ∧ Optimal 0 (extendRule g h l β) :=
  (c.data b a).apply

#print axioms optimal
end Layer
end Colouring.Continuum.Strip
