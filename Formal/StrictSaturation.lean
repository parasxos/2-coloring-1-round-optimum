module

public import StrictCurves

@[expose] public section

/-!
Z04. On the zero plateau each rotated threshold reaches the upper
trace. The comparison with a free coordinate is strict outside the
null graph of a degree.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma free_graph {d : I × I → I} (hd : Measurable d) :
    ∀ᵐ p : I × I, ∀ᵐ z : I, p.1 ≠ d (p.2,z) := by
  have e : ∀ᵐ q : (I × I) × I, q.2 ≠ d q.1 := by
    have m : MeasurableSet {q : (I × I) × I | q.2 ≠ d q.1} :=
      (measurableSet_eq_fun measurable_snd (hd.comp measurable_fst)).compl
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m]
    exact Eventually.of_forall fun x => volume.ae_ne (d x)
  have w : MeasurePreserving (fun p : (I × I) × I => ((p.1.2,p.2),p.1.1)) volume volume :=
    (show MeasurePreserving (Prod.swap : T → (I × I) × I) volume volume from Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have u := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at u
  exact Measure.ae_ae_of_ae_prod u

lemma value_upper (ha : Alternating f) {i x z : I} (h : f (z,i,x) ≠ true) :
    (inDeg f (i,x):ℝ) ≤ 1 - (z:ℝ) := by
  have sub : {w | f (w,i,x) = true} ⊆ Ioi z := by
    intro w hw
    exact lt_of_not_ge (fun e => h (Bool.le_iff_imp.mp (ha e le_rfl le_rfl) hw))
  have a : (inDeg f (i,x):ℝ) ≤ volume.real (Ioi z) := measureReal_mono sub
  rw [measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal
    (sub_nonneg.mpr z.2.2)] at a
  exact a

lemma zero_comparison (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, ∀ x : I, threshold f (x,p.1) = 0 →
      p.2 < upperTrace f p.1 → (x:ℝ) ≤ outDeg f p := by
  filter_upwards [prior_response h hf,full_implies_zero hf h] with p hp hq
  intro x hx hr
  by_contra! h'
  have one : ∀ᵐ i : I, f (i,p) = true := by
    filter_upwards [hp,volume.ae_ne (0:I)] with i hi hi'
    apply hi.mpr
    have ne : f (x,i,p.1) ≠ true :=
      fun he => (threshold_pos ha (lt_of_le_of_ne i.2.1 (Ne.symm hi')) he).ne' hx
    linarith only [h',value_upper ha ne]
  have e : (inDeg f p:ℝ) = 1 := by
    change volume.real {i | f (i,p) = true} = 1
    have q : {i | f (i,p) = true} =ᵐ[volume] univ :=
      one.mono fun _ he => iff_of_true he (mem_univ _)
    rw [measureReal_congr q,probReal_univ]
  exact hr.not_ge (le_of_outDeg_zero ha (hq.1 e))

theorem zero_saturates (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, threshold f p = 0 →
      threshold f (p.2,σ p.1) = upperTrace f p.2 := by
  have a := zero_comparison hf ha h
  rw [Measure.volume_eq_prod] at a
  have b := Measure.ae_ae_of_ae_prod a
  filter_upwards [free_graph (outDeg_meas hf),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae b,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (0:I))] with p hp he hx
  intro hz
  have u : σ p.1 < 1 := show 1 - (p.1:ℝ) < 1 from
    sub_lt_self _ (show (0:ℝ) < p.1 from lt_of_le_of_ne p.1.2.1 (fun e => hx (Subtype.ext e.symm)))
  apply le_antisymm (threshold_le_upperTrace _ _ u)
  have sub : Iio (upperTrace f p.2) ≤ᵐ[volume] {z | f (p.2,z,σ p.1) = true} := by
    filter_upwards [hp,he] with z hne hv
    intro hr
    by_contra hn
    have v := hv p.1 hz hr
    have e : (outDeg f (p.2,z):ℝ) ≤ 1 - (1-(p.1:ℝ)) :=
      value_upper (flipOuter_alt ha) (i:=z) (x:=p.2) (z:=σ p.1) hn
    exact hne (Subtype.ext (by linarith only [e,v]))
  have q := len_ae sub
  rw [measureReal_def volume (Iio _),unitInterval.volume_Iio,
    ENNReal.toReal_ofReal (upperTrace f p.2).2.1] at q
  exact q

#print axioms zero_saturates
end Colouring.Continuum
