module

public import Bottom

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def fullRows (f : Rule) : Set I := {x | ∀ z : I, 0 < z → 0 < threshold f (x,z)}
def fullCols (f : Rule) : Set I := {y | ∀ z : I, 0 < z → 0 < threshold f (z,y)}

def leftLow (f : Rule) : Set (I × I) :=
  {p | 0 < p.1 ∧ ∀ z : I, 0 < z → f (z,p.1,p.2) = true}
def centerLow (f : Rule) : Set (I × I) :=
  {p | p.1 = 0 ∨ p.2 = 0 ∨ (0:I) < threshold f p}
def rightLow (f : Rule) : Set (I × I) :=
  {p | 0 < p.1 ∧ ∀ z : I, 0 < z → f (p.2,p.1,z) = true}

lemma all_meas {X : Type} [MeasurableSpace X] {P : X → I → Prop}
    (hm : ∀ i, MeasurableSet {x | P x i}) (h : ∀ x, Monotone (P x)) :
    MeasurableSet {x | ∀ i : I, 0 < i → P x i} := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 by exact zero_lt_one)
  have he : {x | ∀ i : I, 0 < i → P x i} = ⋂ n, {x | P x (v n)} := by
    ext x; simp only [mem_iInter,mem_ofPred_eq]
    refine ⟨fun hx n => hx _ (hv n).1,fun hx i hi => ?_⟩
    obtain ⟨n,hn⟩ := (hv'.eventually (gt_mem_nhds hi)).exists
    exact h x (le_of_lt hn) (hx n)
  rw [he]
  exact MeasurableSet.iInter fun n => hm _

variable {f : Rule}

lemma rows_meas (hf : Measurable f) (ha : Alternating f) : MeasurableSet (fullRows f) := by
  apply all_meas
  · intro i
    exact measurableSet_lt measurable_const ((threshold_meas hf).comp
      (measurable_id.prodMk measurable_const))
  · exact fun x _ _ h h' => lt_of_lt_of_le h' (threshold_mono ha (show (x,_) ≤ (x,_) from ⟨le_rfl,h⟩))

lemma cols_meas (hf : Measurable f) (ha : Alternating f) : MeasurableSet (fullCols f) := by
  apply all_meas
  · intro i
    exact measurableSet_lt measurable_const ((threshold_meas hf).comp
      (measurable_const.prodMk measurable_id))
  · exact fun x _ _ h h' => lt_of_lt_of_le h' (threshold_mono ha (show (_,x) ≤ (_,x) from ⟨h,le_rfl⟩))

lemma leftLow_meas (hf : Measurable f) (ha : Alternating f) : MeasurableSet (leftLow f) := by
  refine (measurableSet_lt measurable_const measurable_fst).inter (all_meas ?_ ?_)
  · intro i
    exact (event_meas hf).preimage (show Measurable fun p : I × I => (i,p) by fun_prop)
  · exact fun _ _ _ h => Bool.le_iff_imp.mp (ha h le_rfl le_rfl)

lemma rightLow_meas (hf : Measurable f) (ha : Alternating f) : MeasurableSet (rightLow f) := by
  refine (measurableSet_lt measurable_const measurable_fst).inter (all_meas ?_ ?_)
  · intro i
    exact (event_meas hf).preimage (show Measurable fun p : I × I => (p.2,p.1,i) by fun_prop)
  · exact fun _ _ _ h => Bool.le_iff_imp.mp (ha le_rfl le_rfl h)

lemma centerLow_meas (hf : Measurable f) : MeasurableSet (centerLow f) :=
  by
    have h₁ : MeasurableSet {p : I × I | p.1 = 0} := measurableSet_eq_fun measurable_fst measurable_const
    have h₂ : MeasurableSet {p : I × I | p.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    have h₃ := measurableSet_lt (f := fun _ : I × I => (0:I)) (g := threshold f)
      measurable_const (threshold_meas hf)
    exact h₁.union (h₂.union h₃)

lemma threshold_pos (ha : Alternating f) {x b y : I} (hb : 0 < b) (h : f (x,b,y) = true) :
    0 < threshold f (x,y) := by
  have hsub : Iic b ⊆ {i : I | f (x,i,y) = true} :=
    fun _ hi => Bool.le_iff_imp.mp (ha le_rfl hi le_rfl) h
  have hh := measureReal_mono (μ := volume) hsub
  rw [measureReal_def volume (Iic b),unitInterval.volume_Iic,ENNReal.toReal_ofReal b.2.1] at hh
  exact lt_of_lt_of_le (show (0:ℝ) < b from hb) hh

lemma bit_of_lt (ha : Alternating f) {x b y : I} (h : b < threshold f (x,y)) :
    f (x,b,y) = true := by
  by_contra he
  have hsub : {i : I | f (x,i,y) = true} ⊆ Iic b :=
    fun _ hi => le_of_not_gt fun h' => he (Bool.le_iff_imp.mp (ha le_rfl h'.le le_rfl) hi)
  have hh := measureReal_mono (μ := volume) hsub
  rw [measureReal_def volume (Iic b),unitInterval.volume_Iic,ENNReal.toReal_ofReal b.2.1] at hh
  exact h.not_ge hh

lemma center_mass (hf : Measurable f) :
    volume.real (centerLow f) = 1-volume.real {p | threshold f p = 0} := by
  have h : centerLow f =ᵐ[volume] {p | threshold f p = 0}ᶜ := by
    have hz : ∀ᵐ x : I, x ≠ 0 := Measure.ae_ne volume _
    have a : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
    have b : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
    filter_upwards [a.quasiMeasurePreserving.tendsto_ae.eventually hz,
      b.quasiMeasurePreserving.tendsto_ae.eventually hz] with p hp hq
    simp [centerLow,hp,hq,lt_iff_le_and_ne,ne_comm]
  rw [measureReal_congr h,measureReal_compl (measurableSet_eq_fun (threshold_meas hf) measurable_const),
    probReal_univ]
end Colouring.Continuum
