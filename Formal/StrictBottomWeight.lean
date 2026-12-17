module

public import StrictBottomExterior
public import TreeBottom
public import SharpSign

@[expose] public section


/-!
Z04. Express the left and right bottom weights by degree sections.
On the support of the positive part they reduce to upper traces.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma in_full_iff (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i)
    (y : I) : (i,y) ∈ leftLow f ↔ (inDeg f (i,y):ℝ) = 1 := by
  constructor
  · intro h
    have sub : Ioi (0:I) ⊆ {z : I | f (z,i,y) = true} := fun z hz => h.2 z hz
    have e := measureReal_mono (μ:=volume) sub
    rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi] at e
    simp at e
    exact le_antisymm (inDeg f (i,y)).2.2 e
  · intro h
    refine ⟨hi,?_⟩
    intro z hz
    have m : Measurable (fun w : I => f (w,i,y)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    obtain ⟨w,hw,hw'⟩ := low_hit hz (mass_one_ae m h)
    exact Bool.le_iff_imp.mp (ha hw.2.le le_rfl le_rfl) hw'

lemma weight_bounds (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ i, wL f i ≤ 1-(upperTrace f i:ℝ) ∧
      (i < lowerCut f → wL f i = 1-(upperTrace f i:ℝ)) := by
  have e := (full_implies_zero hf h).and (trace_zero_degree hf ha h)
  rw [Measure.volume_eq_prod] at e
  filter_upwards [volume.ae_ne (0:I),Measure.ae_ae_of_ae_prod e] with i hi hu
  have hi' : 0 < i := lt_of_le_of_ne i.2.1 (Ne.symm hi)
  have he : wL f i = volume.real {y | (inDeg f (i,y):ℝ) = 1} := by
    have m : MeasurableSet {y | (i,y) ∈ leftLow f} :=
      (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
    change (∫ y, {y | (i,y) ∈ leftLow f}.indicator (1:I → ℝ) y) = _
    rw [integral_indicator_one m]
    exact congrArg volume.real (Set.ext fun y => in_full_iff hf ha hi' y)
  rw [he,← outBand_zero ha]
  constructor
  · exact len_ae (hu.mono fun _ hy => hy.1.1)
  · intro hl
    apply measureReal_congr
    filter_upwards [hu] with y hy
    refine ⟨hy.1.1,fun hz => ?_⟩
    have e := (hy.2.1 hz).1
    change (inDeg f (i,y):ℝ) = 1 - (lowerTrace f i:ℝ) at e
    rw [trace_below_cut hf ha h hl] at e
    simpa using e

private lemma exterior_weight (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {i j : I} (hi : lowerCut f < i) (hj : 0 < j) :
    1 ≤ (upperTrace f i:ℝ) + upperTrace (flipOuter f) j := by
  have v : (lowerCut (flipOuter f):ℝ) ≤ upperTrace (flipOuter f) j :=
    lowerCut_le_upperTrace _ hj
  linarith only [v,exterior_trace hf ha h hi]

lemma bottom_weight_formula (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, max (wL f p.2 + wR f p.1 - 1) 0 =
      max (1-(upperTrace f p.2:ℝ)-upperTrace (flipOuter f) p.1) 0 := by
  have w (g : Rule) (hg : Measurable g) (ha : Alternating g) (h : Minimal 0 g) :=
    ((weight_bounds hg ha h).and (volume.ae_ne (0:I))).and (volume.ae_ne (lowerCut g))
  have hr := w (flipOuter f) (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae hr,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (w f hf ha h)]
    with p hu hv
  obtain ⟨⟨⟨ux,ux'⟩,hx⟩,hxt⟩ := hu
  obtain ⟨⟨⟨uy,uy'⟩,hy⟩,hyq⟩ := hv
  rw [wR_eq]
  by_cases e : 1 ≤ (upperTrace f p.2:ℝ) + upperTrace (flipOuter f) p.1
  · rw [max_eq_right (by linarith only [ux,uy,e] :
      wL f p.2 + wL (flipOuter f) p.1 - 1 ≤ 0),max_eq_right (by linarith only [e] :
      1-(upperTrace f p.2:ℝ)-upperTrace (flipOuter f) p.1 ≤ 0)]
  have l : p.2 < lowerCut f := lt_of_le_of_ne (le_of_not_gt fun h' => e
    (exterior_weight hf ha h h' (lt_of_le_of_ne p.1.2.1 (Ne.symm hx)))) hyq
  have r : p.1 < lowerCut (flipOuter f) := by
    apply lt_of_le_of_ne _ hxt
    apply le_of_not_gt
    intro h'
    have h₁ := exterior_weight (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h)
      h' (lt_of_le_of_ne p.2.2.1 (Ne.symm hy))
    rw [add_comm] at h₁
    exact e h₁
  rw [ux' r,uy' l]
  congr 1; ring

#print axioms bottom_weight_formula
end Colouring.Continuum
