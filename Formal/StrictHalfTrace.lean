module

public import StrictHalfTests
public import SharpReflect

@[expose] public section

/-!
C11 from the raw signed second variation. The two half tests yield
pointwise constancy throughout the open interval by monotonicity.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {s : I} {τ : ℝ} {f : Rule}

private lemma trace_low (ha : Alternating f)
    (e : ∀ i ∈ Ioo (0:I) s, ∀ j ∈ Ioo (0:I) s, upperTrace f i = upperTrace f j) :
    ∀ i ∈ Ioo (0:I) s, upperTrace f i = lowerCut f := by
  intro i hi
  refine le_antisymm ?_ (lowerCut_le_upperTrace f hi.1)
  apply le_iInf
  intro j
  apply le_iInf
  intro hj
  rcases lt_or_ge j s with h|h
  · exact (e i hi j ⟨hj,h⟩).le
  · exact upperTrace_mono ha (hi.2.le.trans h)

private lemma deficit (x : I) : |1-(x:ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [x.2.2],by linarith [x.2.1]⟩

private lemma reflect_mem {i : I} (hi : i ∈ Ioo (0:I) s) :
    reflectLow s i ∈ Ioo (0:I) s :=
  ⟨reflectLow_pos s hi.1,(reflectLow_lt le_rfl _).mpr hi.2⟩

theorem half_flat_pointwise (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (h : Half.Tests τ s (fun i => 1-(upperTrace f (reflectLow s i):ℝ))
      (fun i => 1-(upperTrace (flipOuter f) i:ℝ))) :
    (∀ i ∈ Ioo (0:I) s, upperTrace f i = lowerCut f) ∧
    (∀ i ∈ Ioo (0:I) s, upperTrace (flipOuter f) i = lowerCut (flipOuter f)) := by
  let u := fun i => 1-(upperTrace f (reflectLow s i):ℝ)
  let v := fun i => 1-(upperTrace (flipOuter f) i:ℝ)
  have sp : 0 < s := show (0:ℝ) < s by linarith [a.lt]
  have mu := upperTrace_mono a.alt
  have mv := upperTrace_mono (flipOuter_alt a.alt)
  have hu : Measurable u :=
    measurable_const.sub ((mu.measurable.comp (reflectLow_meas s)).subtype_val)
  have hv : Measurable v := measurable_const.sub mv.measurable.subtype_val
  have eu : MonotoneOn u (Ioo (0:I) s) := by
    intro i hi j hj hij
    apply sub_le_sub_left
    apply mu
    change (reflectLow s j:ℝ) ≤ reflectLow s i
    rw [reflectLow_val hj,reflectLow_val hi]
    exact sub_le_sub_left (show (i:ℝ) ≤ j from hij) _
  have ev : AntitoneOn v (Ioo (0:I) s) := by
    intro i _ j _ hij
    exact sub_le_sub_left (show (upperTrace (flipOuter f) i:ℝ) ≤ upperTrace (flipOuter f) j
      from mv hij) _
  have he := Half.rigid sp hu (fun _ => deficit _) hv (fun _ => deficit _)
    ⟨1-(lowerCut f:ℝ),by linarith [a.cuts.2.2.1],fun i hi =>
      sub_le_sub_left (show (lowerCut f:ℝ) ≤ upperTrace f (reflectLow s i) from
        lowerCut_le_upperTrace _ (reflect_mem hi).1) _⟩
    ⟨1-(lowerCut (flipOuter f):ℝ),by linarith [a.cuts.2.2.2.1],fun i hi =>
      sub_le_sub_left (show (lowerCut (flipOuter f):ℝ) ≤ upperTrace (flipOuter f) i from
        lowerCut_le_upperTrace _ hi.1) _⟩ eu ev h
  constructor
  · apply trace_low a.alt
    intro i hi j hj
    have e := (he _ (reflect_mem hi)).1.trans (he _ (reflect_mem hj)).1.symm
    unfold u at e
    rw [reflectLow_involution s i,reflectLow_involution s j] at e
    apply Subtype.ext; linarith only [e]
  · apply trace_low (flipOuter_alt a.alt)
    intro i hi j hj
    have e := (he _ hi).2.trans (he _ hj).2.symm
    unfold v at e
    apply Subtype.ext; linarith only [e]

theorem half_flat (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (h : ∀ b : I → ℝ, Measurable b → (∃ B : ℝ, ∀ i, |b i| ≤ B) → (∀ i, s ≤ i → b i = 0) →
      let z := ∫ i, b i
      let A := ∫ i, b i*(1-(upperTrace f (reflectLow s i):ℝ))
      let C := ∫ i, b i*(1-(upperTrace (flipOuter f) i:ℝ))
      τ*z*(A+C)-A*C ≤ τ*z^2) :
    (∀ᵐ i : I, 0 < i → i < s → upperTrace f i = lowerCut f) ∧
    (∀ᵐ i : I, 0 < i → i < s → upperTrace (flipOuter f) i = lowerCut (flipOuter f)) := by
  obtain ⟨u,v⟩ := half_flat_pointwise a hs h
  exact ⟨Eventually.of_forall fun i hi e => u i ⟨hi,e⟩,
    Eventually.of_forall fun i hi e => v i ⟨hi,e⟩⟩

#print axioms half_flat
end Colouring.Continuum
