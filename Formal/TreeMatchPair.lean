module

public import TreeMatchHit
public import SharpMatchActive

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData pairValue)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k:Rule} {r x y l : I} {p:Blocks} {π:ℝ}

/-! K08. Combine both sides of the actual weighted active pair test. -/

theorem Fresh.active_test (a:Source g r) (d:Fresh g h r l p)
    (hA:0<WeightedLayer.total g) {η:ℝ}
    (ht:∀ᵐ v:Pair,lowerCut g<v.2 → 0<D g v.1 v.2 →
      1-(r:ℝ)-(∫ x,(inDeg h (x,v.1):ℝ))+η*(r:ℝ)≤pairValue h r v) :
    active g r l η := by
  have he:=ht.and ((d.missing a).and ((ae_after d.idle).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (d.prefix_floor a))))
  obtain ⟨v,⟨hv,hm,ho,hf⟩,hx,hy,h₀,h₁⟩:=a.hit hA he
  have hp:0<D g v.1 v.2 := lt_trans (sub_pos.mpr a.pins.state.right) h₀
  have hw : ∀ᵐ z,h (v.1,v.2,z)=g (v.1,v.2,z) :=
    ho.mono fun _ hz=>hz (.inl (fun h=>hx.2.not_gt h.1))
  have hd : D h v.1 v.2=D g v.1 v.2 := by
    change Collapse.Y h v=Collapse.Y g v
    rw [←Collapse.int_out d.meas,←Collapse.int_out a.pins.state.meas]
    exact integral_congr_ae (hw.mono fun z hz=>by cases hg:g (v.1,v.2,z) <;> simp [bits,event,Set.indicator,hz,hg])
  have hu:=debt_paid d.meas (hv hy hp)
  rw [hd] at hu
  obtain ⟨h₃,h₄⟩:=debt_lower d.meas r (hm hx hy)
  have hc:=payment_scalar h₀.le
    (sub_le_sub_right (show t g≤q g from a.pins.order.le) (r:ℝ)) h₃ h₄ hu
  refine ⟨_,hp,h₁,le_trans ?_ hc⟩
  have hl : l≤outDeg g v:=d.size.trans h₀.le
  have hh : lowerCut g≤σ (outDeg g v):=by
    change q g ≤ 1 - D g v.1 v.2
    linarith only [h₁]
  have h₅:=triangle_charge d.meas a.pins.state.alt (x:=v.1) (w:=v.2) hl hh hw (hf hy)
  change (l:ℝ)*(D g v.1 v.2-l/2)≤cost h v at h₅
  linarith only [h₅]

#print axioms Fresh.active_test
end Colouring.Continuum.Residual.Arms.Step
