module

public import StripReady
public import StrictShellPrice
public import TreeStripPin

@[expose] public section


/-! A07. Saturation of the whole low outgoing segment at upper markers. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
lemma split {F : I → ℝ} (hf : Integrable F volume) (i : I) :
    (∫ x, F x) = (∫ x in Iio i, F x)+(∫ x in Ioi i, F x) := by
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_add (hf.indicator measurableSet_Iio) (hf.indicator measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne i] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [h,h.not_gt]
  simp [h,h.not_gt]

lemma high (a : Endpoint f g e X s m) {i : I} (hi : σ (firstLow f) < i) :
    1-q g < (i:ℝ) :=
  show (σ (lowerCut g):ℝ)<(i:ℝ) from
    (unitInterval.symm_le_symm.mpr a.firstLow_term.leL).trans_lt hi

lemma low_portion (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    ∀ᵐ r:Pair, σ (firstLow f) < r.1 →
      (∫ z in Iio (lowerCut (flipOuter g)), W h r.1 r.2 z) = μ g r.2 := by
  have c := a.firstLow_term.flip
  have hs := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (ae_fwd (zero_saturates c.meas c.alt c.opt))
  have hg := ae_rev (Terminal.graph_null (upperTrace_mono c.alt).measurable)
  filter_upwards [ae_after b.idle,measurePreserving_fst.quasiMeasurePreserving.ae hs,
    measurePreserving_snd.quasiMeasurePreserving.ae hg] with r hr hs' hn hi
  let S := {z | z < lowerCut (flipOuter g) ∧ r.2 < upperTrace (flipOuter g) z}
  have hm : MeasurableSet S := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono c.alt).measurable.subtype_val)
  change _ = volume.real S
  rw [← integral_indicator_one hm,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [hr,hs',hn] with z hz hs'' hn'
  by_cases hu : z < lowerCut (flipOuter g)
  · have he : threshold (flipOuter g) (z,r.1) = upperTrace (flipOuter g) z := by
      simpa using hs'' (c.low_zero (unitInterval.symm_lt_comm.mp hi) hu)
    have ho := hz (.inr hu)
    rw [indicator_of_mem (show z∈Iio _ from hu)]
    rcases lt_or_gt_of_ne hn' with h|h
    · rw [indicator_of_mem (show z∈S from ⟨hu,h⟩)]
      exact W_true (ho.trans (bit_of_lt c.alt (h.trans_eq he.symm)))
    rw [indicator_of_notMem (show z∉S from fun he => h.not_gt he.2)]
    exact W_false fun h' => h.not_ge ((threshold_of_bit c.alt (show flipOuter g (z,r.2,r.1)=true from
      ho.symm.trans h')).trans_eq he)
  rw [indicator_of_notMem (show z∉Iio _ from hu),
    indicator_of_notMem (show z∉S from fun he => hu he.1)]

lemma band_exact (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    ∀ᵐ r:Pair, σ (firstLow f) < r.1 → r.2 ∈ band g →
      1-t g+μ g r.2-(mark h b.meas r.1).w g r.2 = Stripe.row (mark h b.meas r.1).left r.2 := by
  filter_upwards [low_portion a b,ae_after (b.high_out a)] with r hr he hi hξ
  let F := fun z => W h r.1 r.2 z
  have hf : Integrable F volume := ((Collapse.bbits b.meas).comp (by fun_prop)).int
  have hu : (∫ z in Ioi (lowerCut g), F z) = ∫ _ in Ioi (lowerCut g), (1:ℝ) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [he] with z hz hz'
    exact W_true (hz (high a hi) hξ.1 hξ.2 hz')
  rw [setIntegral_const,smul_eq_mul,ResetData.length,mul_one] at hu
  change 1-t g+μ g r.2-(∫ z in band g, 1-F z) = ∫ z, F z
  rw [split hf (lowerCut g),initial_split hf a.term.sel.orient,hu,
    show (∫ z in Iio (lowerCut (flipOuter g)), F z) = μ g r.2 from hr hi,
    integral_sub (integrable_const _) hf.integrableOn,setIntegral_const,smul_eq_mul,
    band_mass a.term.sel,mul_one]
  unfold band q
  ring

end ShellLimit

theorem band_left (c : Endpoint f g e X s m) (b : Prefix f g h l p) :
    ∀ᵐ i, σ (firstLow f) < i → i<σ l → ∀ᵐ ξ, ξ ∈ band g →
      1-t g+μ g ξ-(mark h b.meas i).w g ξ = Stripe.row (mark h b.meas i).left ξ := by
  filter_upwards [ae_fwd (ShellLimit.band_exact c b)] with i hi hi' _
  exact hi.mono fun _ he => he hi'

#print axioms band_left

end Colouring.Continuum.Strip
