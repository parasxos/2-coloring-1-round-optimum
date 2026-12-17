module

public import StrictShellReady
public import TreeSplitTail

@[expose] public section


/-! A07. The joined marker sees the full price of each unchanged low outgoing segment. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


lemma Split.tail_volume (ha : Alternating g) (y : I) : Split.tail g 1 y = exc g y := by
  let S := {z | z < lowerCut g ∧ y < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono ha).measurable.subtype_val)
  change _ = volume.real S
  rw [← integral_indicator_one hm,Split.tail,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x<lowerCut g <;> simp [S,hx,Set.indicator]

theorem single_low (c : Endpoint f g e X s m) (b : Prefix f g h l p) :
    ∀ᵐ i, σ (firstLow f) < i → i<σ l → ∀ᵐ y, y∈Ioo (lowerCut (flipOuter g)) (σ l) →
      Stripe.row ((mark h b.meas i).single g l).left y = 1-t g+Split.tail (flipOuter g) 1 y := by
  filter_upwards [ae_fwd (ShellLimit.low_portion c b),ae_fwd (ae_after (b.earlier c)),
    ae_fwd (ae_after (b.high_out c))] with i hi he hf hiq _
  filter_upwards [hi,he,hf,volume.ae_ne (lowerCut g)] with y hy hy' hy'' hyn hh
  let a := (mark h b.meas i).single g l
  let F := fun z => a.left (y,z)
  have ih : Integrable F volume := (a.bl.bd.comp (measurable_const.prodMk measurable_id)).int
  have hm : y∈zone g l := (lt_or_gt_of_ne hyn).elim
    (fun e => Or.inr ⟨hh.1,e⟩) (fun e => Or.inl ⟨e,hh.2⟩)
  have h₀ : (∫ z in Iio (lowerCut (flipOuter g)), F z) = μ g y := by
    refine Eq.trans ?_ (hy hiq)
    apply setIntegral_congr_fun measurableSet_Iio
    intro z hz
    exact Marker.keep (v:=(mark h b.meas i).left) (r:=1)
      (show (y,z)∉zone g l ×ˢ zone g l from fun he =>
        he.2.elim (fun h => hz.not_gt (c.term.sel.orient.trans_lt h.1)) (fun h => hz.not_gt h.1))
  have h₁ : (∫ z in Ioi (lowerCut (flipOuter g)), F z) =
      ∫ _ in Ioi (lowerCut (flipOuter g)), (1:ℝ) := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [hy',hy'',volume.ae_ne (lowerCut g),volume.ae_ne (σ l)] with z hz hz' hn hr hu
    change Marker.setTo (zone g l ×ˢ zone g l) 1 (mark h b.meas i).left (y,z) = 1
    rcases lt_or_gt_of_ne hr with r|r
    · exact Marker.put (show (y,z)∈zone g l ×ˢ zone g l from ⟨hm,(lt_or_gt_of_ne hn).elim
        (fun e => Or.inr ⟨hu,e⟩) (fun e => Or.inl ⟨e,r⟩)⟩)
    have hq := (child_gap c b).1.trans r
    rw [Marker.keep (show (y,z)∉zone g l ×ˢ zone g l from fun he =>
      he.2.elim (fun h => r.not_gt h.2) (fun h => hq.not_gt h.2))]
    rcases lt_or_gt_of_ne hyn with e|e
    · exact W_true (hz' (ShellLimit.high c hiq) hh.1 e hq)
    exact W_true (hz (ShellLimit.upper c hiq) e (hh.2.trans r) r)
  rw [setIntegral_const,smul_eq_mul,ResetData.length,mul_one] at h₁
  change (∫ z, F z) = _
  rw [ShellLimit.split ih (lowerCut (flipOuter g)),h₀,h₁,Split.tail_volume c.flat.flip.alt,add_comm]
  rfl

#print axioms single_low

end Colouring.Continuum.Strip
