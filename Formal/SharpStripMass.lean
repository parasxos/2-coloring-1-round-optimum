module

public import SharpStripTrace

@[expose] public section


/-! A07. Full rows and columns are initial intervals of the actual
central trace in original coordinates. Their lengths bound the two
collision prices from below throughout the residual interval. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open Collapse (Bounded)

variable {O : Pair → ℝ} {g : Rule} {i j l x y : I}

lemma row_bd (h : Bounded O) (i j : I) : Bounded (row i j O) := by
  let S := {p : Pair | p.2∈Ioo i j}
  have hh := (h.indicator (show MeasurableSet S from measurableSet_Ioo.preimage measurable_snd)).row
  have he : row i j O = fun x => ∫ y, S.indicator O (x,y) := by
    funext x
    rw [row,← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases h : y∈Ioo i j
    · rw [indicator_of_mem h,indicator_of_mem (show (x,y)∈S from h)]
    rw [indicator_of_notMem h,indicator_of_notMem (show (x,y)∉S from h)]
  exact he.symm ▸ hh

lemma col_bd (h : Bounded O) (i j : I) : Bounded (col i j O) := row_bd (h.comp measurable_swap) i j

lemma fullRows_meas (h : Bounded O) (i j : I) : MeasurableSet (fullRows i j O) :=
  measurableSet_Ioo.inter (measurableSet_eq_fun (row_bd h i j).meas measurable_const)

lemma fullCols_meas (h : Bounded O) (i j : I) : MeasurableSet (fullCols i j O) :=
  fullRows_meas (h.comp measurable_swap) i j

lemma row_cap (hg : Measurable g) (hi : i ≤ σ l) (x : I) :
    row i (σ l) (centralTrace g l) x ≤ (σ l:ℝ)-i := by
  have hh : row i (σ l) (centralTrace g l) x ≤ ∫ _ in Ioo i (σ l), (1:ℝ) :=
    setIntegral_mono_on ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      (integrable_const _) measurableSet_Ioo fun _ _ => (ind_box _ _).2
  rwa [setIntegral_const,smul_eq_mul,mul_one,massIoo hi] at hh

lemma row_full (ha : Alternating g) (hx : x∈fullRows i (σ l) (centralTrace g l))
    (hy : y∈Ioo i (σ l)) : threshold g (x,y) < σ l := by
  by_contra! h
  have he : row i (σ l) (centralTrace g l) x = volume.real {z | threshold g (x,z) < σ l ∧
      z ∈ Ioo i (σ l)} := by
    have hm : MeasurableSet {z | threshold g (x,z)<σ l} := measurableSet_lt
      (show Measurable (fun z => threshold g (x,z)) from
        (show Monotone (fun z => threshold g (x,z)) from fun _ _ hz =>
          threshold_mono ha (show (_,_) ≤ (_,_) from ⟨le_rfl,hz⟩)).measurable) measurable_const
    have hh : (fun z => centralTrace g l (x,z)) =
        {z | threshold g (x,z)<σ l}.indicator (1:I→ℝ) := by
      funext z
      by_cases hz : threshold g (x,z)<σ l <;> simp [centralTrace,hz]
    rw [row,hh,integral_indicator_one hm,measureReal_def,Measure.restrict_apply hm]
    rfl
  have hs : {z | threshold g (x,z) < σ l ∧ z ∈ Ioo i (σ l)} ⊆ Ioo i y :=
    fun z hz => ⟨hz.2.1,lt_of_not_ge fun h' => hz.1.not_ge
      (h.trans (threshold_mono ha (show (x,y) ≤ (x,z) from ⟨le_rfl,h'⟩)))⟩
  have hh := measureReal_mono (μ:=volume) hs
  rw [← he,hx.2,massIoo hy.1.le] at hh
  linarith only [hh,show (y:ℝ)<σ l from hy.2]

lemma row_floor (hg : Measurable g) (ha : Alternating g) (hx : x∈Ioo i (σ l)) :
    volume.real (fullCols i (σ l) (centralTrace g l)) ≤ row i (σ l) (centralTrace g l) x := by
  have he := fullCols_meas (central_bd hg l) i (σ l)
  have hh : (∫ y in Ioo i (σ l), (fullCols i (σ l) (centralTrace g l)).indicator (1:I→ℝ) y)
      ≤ row i (σ l) (centralTrace g l) x := by
    apply setIntegral_mono_on ((integrable_const 1).indicator he).integrableOn
      ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn measurableSet_Ioo
    intro y _
    by_cases hy : y∈fullCols i (σ l) (centralTrace g l)
    · have hp : threshold g (x,y) < σ l := row_full (x:=y) (y:=x) (i:=i) (l:=l) (flipOuter_alt ha) hy hx
      rw [indicator_of_mem hy]
      simp [centralTrace,hp]
    rw [indicator_of_notMem hy]
    exact (ind_box _ _).1
  rwa [integral_indicator_one he,measureReal_def,Measure.restrict_apply he,
    inter_eq_self_of_subset_left (show fullCols i (σ l) (centralTrace g l) ⊆ Ioo i (σ l)
      from fun _ h => h.1)] at hh

set_option maxHeartbeats 650000 in
lemma col_floor (hg : Measurable g) (ha : Alternating g) (hy : y∈Ioo i (σ l)) :
    volume.real (fullRows i (σ l) (centralTrace g l)) ≤ col i (σ l) (centralTrace g l) y :=
  row_floor (l:=l) (i:=i) (x:=y) (flipOuter_meas hg) (flipOuter_alt ha) hy

lemma row_location (hg : Measurable g) (ha : Alternating g)
    (hx : x ∈ fullRows i (σ l) (centralTrace g l)) :
    (x:ℝ)-i ≤ volume.real (fullRows i (σ l) (centralTrace g l)) := by
  have hs : Ioo i x ⊆ fullRows i (σ l) (centralTrace g l) := by
    intro z hz
    refine ⟨⟨hz.1,hz.2.trans hx.1.2⟩,le_antisymm (row_cap hg (hx.1.1.trans hx.1.2).le _) ?_⟩
    rw [← hx.2]
    exact setIntegral_mono_on
      ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      measurableSet_Ioo fun y _ => central_anti ha l (show (z,y)≤(x,y) from ⟨hz.2.le,le_rfl⟩)
  rw [← massIoo hx.1.1.le]
  exact measureReal_mono hs

lemma missing_nonneg (hg : Measurable g) (hi : i ≤ σ l) :
    0 ≤ missing i (σ l) (centralTrace g l) :=
  integral_nonneg fun x => sub_nonneg.mpr (row_cap hg hi x)

lemma missing_hole (_hg : Measurable g) (ha : Alternating g) (hi : i ≤ σ l)
    (hd : 0 < missing i (σ l) (centralTrace g l)) :
    ∃ j:I, i < j ∧ j<σ l ∧ ∃ x:I, i < x ∧ x<σ l ∧
      ∀ y:I, i < y → y<σ l → g (x,y,j)=true := by
  by_contra! h
  have hh : missing i (σ l) (centralTrace g l)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    have he : row i (σ l) (centralTrace g l) x = ∫ _ in Ioo i (σ l), (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro j hj
      obtain ⟨y,_,hy,he⟩ := h j hj.1 hj.2 x hx.1 hx.2
      have hh : threshold g (x,j) < σ l := lt_of_not_ge fun hh =>
        he (bit_of_lt ha (hy.trans_le hh))
      exact indicator_of_mem (show (x,j) ∈ {p | threshold g p<σ l} from hh) _
    rw [he,setIntegral_const,smul_eq_mul,mul_one,massIoo hi,sub_self];rfl
  exact hd.ne' hh

#print axioms row_location
#print axioms missing_hole
end Colouring.Continuum.Strip
