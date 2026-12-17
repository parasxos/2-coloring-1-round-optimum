module

public import UnequalLaw
public import StrictP2Zero
public import StrictEqualOverflow

@[expose] public section


/-!
E06. Choose the crossing of the upper trace with reflection. Neither
continuity of the trace nor a condition at the crossing is needed.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule} {w : I}

structure Crossing (f : Rule) (w : I) : Prop where
  lo : lowerCut (flipOuter f) ≤ w
  hi : w ≤ lowerCut f
  left : lowerCut (flipOuter f) < w → ∀ b, b<w → (upperTrace f b:ℝ) ≤ 1-(w:ℝ)
  right : ∀ b, w<b → b<lowerCut f → 1-(w:ℝ) ≤ upperTrace f b

theorem crossing (h : Selected f) : ∃ w, Crossing f w := by
  let S := {i : I | i ≤ lowerCut f ∧ upperTrace f i ≤ σ i}
  let w := max (lowerCut (flipOuter f)) (sSup S)
  have hlo : lowerCut (flipOuter f) ≤ w := le_max_left _ _
  have sup : sSup S ≤ w := le_max_right _ _
  refine ⟨w,hlo,max_le (show lowerCut (flipOuter f) ≤ lowerCut f from (qt h).2.1)
    (sSup_le fun i hi => hi.1),?_,?_⟩
  · intro ht b hb
    change upperTrace f b ≤ σ w
    by_contra! h'
    have hm : σ (upperTrace f b) < w := by
      rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
      exact h'
    have hm' : sSup S ≤ max b (σ (upperTrace f b)) := by
      apply sSup_le
      intro i hi
      rcases le_total i b with e|e
      · exact le_max_of_le_left e
      apply le_max_of_le_right
      rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]
      exact (upperTrace_mono h.alt e).trans hi.2
    exact (lt_irrefl w) (show w < w from max_lt ht (hm'.trans_lt (max_lt hb hm)))
  · intro b hb hq
    change σ w ≤ upperTrace f b
    by_contra! h'
    have hm : w < σ (upperTrace f b) := by
      rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
      exact h'
    obtain ⟨i,hi,hi'⟩ := exists_between (lt_min hb hm)
    have m : i < b := hi'.trans_le (min_le_left _ _)
    have n : i < σ (upperTrace f b) := hi'.trans_le (min_le_right _ _)
    rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm] at n
    have e : i ∈ S := ⟨(m.trans hq).le,(upperTrace_mono h.alt m.le).trans n.le⟩
    exact hi.not_ge ((le_sSup e).trans sup)

theorem Crossing.no_pair (c : Crossing f w) (h : Selected f)
    (hw : lowerCut (flipOuter f) < w) : P₂ f w = 0 :=
  P₂_zero h c.hi (Eventually.of_forall (c.left hw))

lemma gone_integral (h : Selected f) (hw : w ≤ lowerCut f) :
    gone f w = ∫ i in Ico w (lowerCut f), width f i := by
  have hd : Disjoint (Iio w) (Ico w (lowerCut f)) :=
    disjoint_left.mpr fun _ l r => (show _ < w from l).not_ge r.1
  have hi := width_int h.meas h.alt
  rw [gone,kept,area,← Iio_union_Ico_eq_Iio hw,
    setIntegral_union hd measurableSet_Ico hi.integrableOn hi.integrableOn,
    integral_Iic_eq_integral_Iio,add_sub_cancel_left]

lemma len_Ico (hw : w ≤ lowerCut f) :
    volume.real (Ico w (lowerCut f)) = q f - w := by
  rw [measureReal_def,unitInterval.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hw)]
  rfl

theorem Crossing.gone_lower (c : Crossing f w) (h : Selected f) :
    (u f-((w:ℝ)-t f))*(q f-w) ≤ gone f w := by
  rw [gone_integral h c.hi,mul_comm,← len_Ico c.hi,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on_ae (integrable_const _) (width_int h.meas h.alt).integrableOn
    measurableSet_Ico ?_
  filter_upwards [width_trace h.meas h.alt h.min,volume.ae_ne w] with i he hn
  intro hi
  rw [he hi.2,u]
  linarith only [c.right i (lt_of_le_of_ne hi.1 hn.symm) hi.2]

theorem gone_upper (h : Selected f) (hw : w ≤ lowerCut f) :
    gone f w ≤ u f*(q f-w)+overflow f := by
  have ei := extra_int h.meas h.alt
  have sub : Ico w (lowerCut f) ⊆ Iio (lowerCut f) := fun _ h' => h'.2
  have e : (∫ i in Ico w (lowerCut f), extra f i) ≤ overflow f := by
    rw [← extra_eq h.meas h.alt h.min]
    exact setIntegral_mono_set ei.integrableOn
      (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall fun _ => @sub _)
  have he : gone f w ≤ ∫ i in Ico w (lowerCut f), u f+extra f i := by
    rw [gone_integral h hw]
    apply setIntegral_mono (width_int h.meas h.alt).integrableOn
      ((integrable_const _).add ei).integrableOn
    intro i
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  rw [integral_add (integrable_const _) ei.integrableOn,setIntegral_const,smul_eq_mul,
    len_Ico hw,mul_comm] at he
  exact he.trans (add_le_add le_rfl e)

#print axioms crossing
#print axioms Crossing.gone_lower
#print axioms gone_upper
end Colouring.Continuum.Intermediate
