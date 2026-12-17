module

public import StrictShellFees

@[expose] public section


/-! A07. The actual limiting marker inequality follows by dominated convergence at the residual boundary. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit.SequenceData
variable {δ : ℝ} {M : ℕ → Marker} (c : SequenceData f g l δ M)
include c

lemma iGain : Tendsto (fun n => (M n).iGain g l) atTop (𝓝 (IGain g l)) := by
  have he := c.inc (S:=J g l) (fun _ hx => hx.2)
  have hc := (Conv.const (J g l) (u g)).sub c.cen.swap.row
  exact (he.mul hc.fst).row.integral measurableSet_Ioo

lemma kGain (hg : Measurable g) (hq : lowerCut g < σ l) :
    Tendsto (fun n => (M n).kGain g l) atTop (𝓝 (KGain g l (total g l))) := by
  have he := (c.cost hq).last_limit (total_bd hg l) l
  exact (c.out.swap.mul (he.snd.sub c.cen.row.fst)).row.integral measurableSet_Ioo

lemma oLoss : Tendsto (fun n => (M n).oLoss g l) atTop (𝓝 (OLoss g l)) := by
  have he := (Conv.const (J g l ×ˢ J g l) 1).sub c.cen
  have hh : Conv (J g l ×ˢ J g l) (fun n => (M n).center)
      (fun p => 1-centralTrace g l p) := by
    simpa only [Marker.O,sub_sub_cancel] using he
  exact (hh.mul (Conv.fixed (J g l) (mid_bd g)).fst).row.integral measurableSet_Ioo

lemma profit (hg : Measurable g) (hq : lowerCut g < σ l) (hd : 0<δ) :
    (t g-l)*(∫ ξ in band g, fees f g l ξ) < IGain g l + KGain g l (total g l) - OLoss g l := by
  have he := ((c.iGain.add (c.kGain hg hq)).sub c.oLoss).sub
    (((c.w₁ hq).integral measurableSet_Ioo).const_mul (t g-l))
  exact sub_pos.mp (hd.trans_le (ge_of_tendsto he (Eventually.of_forall c.positive)))

end ShellLimit.SequenceData
open ShellLimit

theorem of_marker (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hl : (l:ℝ) < spikeTarget f) {δ:ℝ} (hd : 0<δ)
    (hs : ∀ᵐ i, σ (firstLow f) < i → i<σ l → δ ≤ (mark h b.meas i).bill f g l) :
    ∃ w₀ w₁, Shell f g l w₀ w₁ := by
  obtain ⟨M,c⟩ := ShellLimit.sequence a b hl hs
  have hg := a.flat.meas
  exact ⟨ShellLimit.total g l-fees f g l,fees f g l,(total_bd hg l).sub (fees_bd f hg l),fees_bd f hg l,
    Eventually.of_forall fun ξ _ => by
      simpa only [Pi.sub_apply,sub_add_cancel] using fees_box a l ξ,
    by rw [sub_add_cancel]; exact c.profit hg (child_gap a b).1 hd⟩

#print axioms of_marker

end Colouring.Continuum.Strip
