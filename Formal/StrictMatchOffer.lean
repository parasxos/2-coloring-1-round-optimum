module

public import StrictMatchOrdered

@[expose] public section


/-! K07. Ordered two-site optimality against measurable joint actions on the high square. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open PairStep ResetData
def offer (h:Rule) (r i j:I) (A B:Set I) :=
  pay h i j A B-(r:ℝ)*(volume.real A+volume.real B)
def bid (h:Rule) (r i j:I) := offer h r i j (inc h i j) (outSet h i j)

lemma gain_offer (hg:Measurable h) (r:I) (U V:Pair→Set I)
    (hu:MeasurableSet {z:Pair×I|z.2∈U z.1}) (hv:MeasurableSet {z:Pair×I|z.2∈V z.1}) (p:Pair) :
    PairStep.gain (2-2*(1-(r:ℝ))) h (PairStep.trial inward U) (PairStep.trial outward V) p =
      offer h r p.1 p.2 (U p) (V p)-bid h r p.1 p.2 := by
  let τ:=1-(r:ℝ)
  obtain ⟨h₁,h₂⟩ := row_change hg inward hu τ (D h p.1 p.2) p (n_int hg p.1) (fun _ => rfl)
  obtain ⟨h₃,h₄⟩ := row_change hg outward hv τ (N h p.1 p.2) p (d_int hg p.2) (fun _ => add_comm _ _)
  rw [PairStep.gain,h₁,h₂,h₃,h₄,bid,offer,offer,pay_orig hg,pay,Hessian.K]
  change (τ-D h p.1 p.2)*(volume.real (U p)-N h p.1 p.2) - (∫ z in U p, N h z p.1) +
      Hessian.charge (flipOuter h) p.2 p.1 +
      ((τ-N h p.1 p.2)*(volume.real (V p)-D h p.1 p.2) - (∫ z in V p, D h p.2 z) +
        Hessian.charge h p.1 p.2) -
      (volume.real (U p)-N h p.1 p.2)*(volume.real (V p)-D h p.1 p.2) = _
  rw [show volume.real (inc h p.1 p.2)=N h p.1 p.2 from rfl,
    show volume.real (outSet h p.1 p.2)=D h p.1 p.2 from rfl]
  unfold τ
  ring
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)

include a c o
theorem offers (U V:Pair→Set I) (hu:MeasurableSet {z:Pair×I|z.2∈U z.1})
    (hv:MeasurableSet {z:Pair×I|z.2∈V z.1}) :
    ∀ᵐ z:Pair,lowerCut g<z.1 → lowerCut g<z.2 →
      offer h r z.1 z.2 (U z) (V z) ≤ bid h r z.1 z.2 := by
  filter_upwards [local_gain a c o (PairStep.trial_meas inward hu) (PairStep.trial_meas outward hv)]
    with z hz hx hy
  exact sub_nonpos.mp ((gain_offer c.meas r U V hu hv z).symm.trans_le (hz hx hy))

#print axioms offers

end Colouring.Continuum.Residual.Arms.Step
