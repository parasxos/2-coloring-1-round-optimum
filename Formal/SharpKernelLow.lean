module

public import SharpHessian
public import TreeKernelCommon
public import StrictLowPin
public import LowProfile

@[expose] public section


/-! P15. A lower bound for all ordered pairs of low ranks. The
outside product vanishes, and the two spectator lengths cost zero. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open Collapse ZPlateau
variable {f : Rule} {s : I}

theorem ordered_K (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : P, 1-(upperTrace (flipOuter f) p.1:ℝ)*(upperTrace f p.2:ℝ) ≤ K f p.1 p.2 := by
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.1 g hg.nullMeasurable
  have he := ordered_response hf ho (fun p => Ioi (upperTrace (flipOuter f) p.1))
    (fun p => Ioi (upperTrace f p.2))
    (measurableSet_lt (α := I) ((upperTrace_mono (flipOuter_alt ha)).measurable.comp
      measurable_fst.fst) measurable_snd)
    (measurableSet_lt (α := I) ((upperTrace_mono ha).measurable.comp measurable_fst.snd) measurable_snd)
  filter_upwards [he] with p hp
  have h₁ : (∫ z in Ioi (upperTrace (flipOuter f) p.1), Tree.incoming (event f) (z,p.1)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz => after_zero_above (flipOuter_alt ha) hz 0)
  have h₂ : (∫ z in Ioi (upperTrace f p.2), Tree.outgoing (event f) (p.2,z)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz => after_zero_above ha hz 0)
  have h₀ (x : I) : volume.real (Ioi x) = 1-(x:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)]
  rw [h₁,h₂,h₀,h₀,one_mul,one_mul] at hp
  change _ ≤ N f p.1 p.2 + D f p.1 p.2 - N f p.1 p.2 * D f p.1 p.2 -
    charge (flipOuter f) p.2 p.1 - charge f p.1 p.2 at hp
  unfold K
  linarith only [hp]

lemma center_response (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : P, ∀ᵐ z, f (p.1,z,p.2) = true ↔ N f p.1 z + D f z p.2 < 1 := by
  have mp : MeasurePreserving (fun p : P × I => (p.1.1,p.2,p.1.2)) volume volume :=
    (MeasurePreserving.prod (MeasurePreserving.id volume) Measure.measurePreserving_swap).comp
      volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae (strict_response hf h)
  rw [Measure.volume_eq_prod] at he
  simp only [zero_div,sub_zero] at he
  exact Measure.ae_ae_of_ae_prod he

lemma Z_nonneg (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : P, 0 ≤ Z f p.1 p.2 := by
  filter_upwards [center_response hf h] with p hp
  apply integral_nonneg_of_ae
  filter_upwards [hp] with z hz
  change (0:ℝ) ≤ _
  by_cases he : f (p.1,z,p.2) = true
  · rw [W_one he,one_mul]
    linarith only [hz.mp he]
  rw [W_zero he,zero_mul]

theorem low_outer (a : FlatLow f s) :
    ∀ᵐ x, x < lowerCut (flipOuter f) → ∀ y, y < lowerCut f → outer f x y = 0 := by
  have he : ∀ᵐ p : T, f p = true ↔ incident f p < 1 := by
    simpa only [zero_div,sub_zero] using strict_response a.meas a.opt
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,
    spectator (flipOuter_meas a.meas) a.flip.alt a.flip.opt] with x hx hs
  intro hl y hy
  apply integral_eq_zero_of_ae
  filter_upwards [hx,measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hn
  by_cases h₁ : f (x,p.1,p.2) = true
  · apply mul_eq_zero_of_right
    apply W_zero
    intro h₂
    have hu : N f x p.1 + D f p.1 p.2 < 1 := hp.mp h₁
    have hh : 1-(upperTrace (flipOuter f) x:ℝ) ≤ N f x p.1 :=
      (hs hl p.1 (lt_of_le_of_ne p.1.2.1 hn.symm)).2
    have hv : 1-(y:ℝ) ≤ D f p.1 p.2 :=
      outDeg_lower a.alt (hy.trans_le (lowerCut _).2.2) h₂
    linarith only [hu,hh,hv,a.cap' _ hl,show (y:ℝ) < lowerCut f from hy]
  exact mul_eq_zero_of_left (W_zero h₁) _

theorem low_F (a : FlatLow f s) :
    ∀ᵐ p : P, p.1 < lowerCut (flipOuter f) → p.2 < lowerCut f →
      1-(upperTrace (flipOuter f) p.1:ℝ)*(upperTrace f p.2:ℝ) ≤ F₂ f p.1 p.2 := by
  filter_upwards [ordered_K a.meas a.alt a.opt,Z_nonneg a.meas a.opt,
    measurePreserving_fst.quasiMeasurePreserving.ae (low_outer a)] with p hp hz ho
  intro hx hy
  rw [F₂,ho hx _ hy,sub_zero]
  exact hp.trans (le_add_of_nonneg_right hz)

#print axioms low_F
end Colouring.Continuum.Hessian
