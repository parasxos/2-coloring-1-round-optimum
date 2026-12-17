module

public import StrictChildBenefit
public import UnequalRows

@[expose] public section


/-! E04 and E05. The gain on the changed square counts only the
high incoming degree since the low-high-low word is excluded. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree
variable {f : Rule} {w t : I} {τ : ℝ}

lemma surplus_general (hf : Measurable f) (hn : Removal.no_peak f w) (τ : ℝ) :
    ∀ᵐ x, x ≤ w → surplus f τ w x = Child.incomingGain f w (2*(1-(w:ℝ))-τ) x := by
  have H := reverse_outer.quasiMeasurePreserving.ae hn
  rw [Measure.volume_eq_prod] at H
  filter_upwards [Measure.ae_ae_of_ae_prod H] with x hx
  intro l
  rw [surplus,Child.incomingGain,show Ioc w (1:I) = Ioi w from by
    ext a; exact and_iff_left a.2.2]
  apply setIntegral_congr_ae measurableSet_Ioi
  rw [Measure.volume_eq_prod] at hx
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with a ha
  intro m
  have eq : Collapse.n f (a,x) = Child.Y f w x a := by
    rw [← Collapse.int_in hf,Child.Y,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [ha] with z hz
    rcases lt_or_ge w z with e|e
    · exact (indicator_of_mem (show z ∈ Ioc w (1:I) from ⟨e,z.2.2⟩) (fun u => bits f (u,a,x))).symm
    rw [indicator_of_notMem (show z ∉ Ioc w (1:I) from fun s => s.1.not_ge e)]
    exact indicator_of_notMem (show (z,a,x) ∉ event f from fun k =>
      (show w < a from m).not_ge (hz k e l)) _
  rw [eq]
  congr 2
  ring

theorem surplus_eq (h : Selected f) (hw : 2*(w:ℝ) < 1) :
    ∀ᵐ x, x ≤ w → surplus f 1 w x = Child.incomingGain f w (1-2*(w:ℝ)) x := by
  have hn := Removal.no_peak_of h.alt (h.response.mono (fun _ hx => hx.mp)) (s:=w) (by linarith)
  simpa only [show 2*(1-(w:ℝ))-1 = 1-2*(w:ℝ) by ring] using surplus_general h.meas hn 1

theorem surplus_lower (h : Selected f) (hw : 2*(w:ℝ) < 1)
    (hz : 9/8*(1-2*(w:ℝ)) ≤ 1-(w:ℝ)) :
    let k := 1-2*(w:ℝ)
    ∀ᵐ x, x ≤ w → ((w:ℝ)^2-(k/8)^2)/2 -
      Real.sqrt (((w:ℝ)-k/8)*Child.highLoss f w k/k) ≤ surplus f 1 w x := by
  dsimp only
  filter_upwards [surplus_eq h hw] with x hx
  intro l
  rw [hx l]
  simpa only [show 1-(w:ℝ)-(1-2*(w:ℝ)) = w by ring] using
    Child.incoming_bound h.meas h.alt l (by linarith) hz

theorem surplus_sum (h : Selected f) (hw : 2*(w:ℝ) < 1) (ht : t ≤ w)
    (hz : 9/8*(1-2*(w:ℝ)) ≤ 1-(w:ℝ)) :
    let k := 1-2*(w:ℝ)
    ((w:ℝ)-t)*(((w:ℝ)^2-(k/8)^2)/2 -
      Real.sqrt (((w:ℝ)-k/8)*Child.highLoss f w k/k)) ≤ ∫ x in Ioc t w, surplus f 1 w x := by
  dsimp only
  rw [← Tree.len ht,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on_ae (integrable_const _) (surplus_int h.meas _ _).integrableOn
    measurableSet_Ioc ?_
  filter_upwards [surplus_lower h hw hz] with x hx
  exact fun l => hx l.2

#print axioms surplus_sum
end Colouring.Continuum.Intermediate
