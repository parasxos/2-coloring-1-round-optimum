module

public import StrictFlipInverse
public import SharpInversion

@[expose] public section

/-!
The degree sections used by Z02 are the one-sided traces of the threshold.
At individual atoms the two inclusions leave the boundary unspecified.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def lowerTrace (f : Rule) (y : I) := ⨅ z : I, ⨅ _ : 0 < z, threshold f (z,y)
def inverseTrace (f : Rule) (y : I) := volume.real {z : I | upperTrace f z ≤ y}

variable {f : Rule}

lemma lowerTrace_mono (ha : Alternating f) : Monotone (lowerTrace f) := by
  intro i j hij
  exact iInf_mono fun z => iInf_mono fun _ =>
    threshold_mono ha (show (z,i) ≤ (z,j) from ⟨le_rfl,hij⟩)

theorem inDeg_one_of_lt (ha : Alternating f) {i y : I} (h : i < lowerTrace f y) :
    (inDeg f (i,y):ℝ) = 1 := by
  have sub : Ioi (0:I) ⊆ {z : I | f (z,i,y) = true} := by
    intro z hz
    exact bit_of_lt ha (h.trans_le (iInf_le_of_le z (iInf_le_of_le hz le_rfl)))
  have hh := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Ioi (0:I)),unitInterval.volume_Ioi] at hh
  exact le_antisymm (inDeg f (i,y)).2.2 (by simp at hh; exact hh)

theorem le_lowerTrace_of_inDeg_one (ha : Alternating f) {i y : I}
    (h : (inDeg f (i,y):ℝ) = 1) : i ≤ lowerTrace f y := by
  apply le_iInf; intro z; apply le_iInf; intro hz
  by_contra! h'
  have sub : {w : I | f (w,i,y) = true} ⊆ Ioi z := by
    intro w hw
    change z < w; apply lt_of_not_ge
    intro e
    exact h'.not_ge (threshold_of_bit ha (Bool.le_iff_imp.mp (ha e le_rfl le_rfl) hw))
  have hh : (inDeg f (i,y):ℝ) ≤ volume.real (Ioi z) := measureReal_mono sub
  rw [h,measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal
    (sub_nonneg.mpr z.2.2)] at hh
  linarith only [hh,show (0:ℝ) < z from hz]

theorem le_of_outDeg_zero (ha : Alternating f) {i y : I} (h : (outDeg f (i,y):ℝ) = 0) :
    upperTrace f i ≤ y := by
  apply iSup_le; intro z; apply iSup_le; intro hz
  by_contra! h'
  have sub : Ioi z ⊆ {w | f (i,y,w) = true} :=
    fun _ hw => Bool.le_iff_imp.mp (ha le_rfl le_rfl (le_of_lt hw)) (bit_of_lt ha h')
  have hh : volume.real (Ioi z) ≤ (outDeg f (i,y):ℝ) := measureReal_mono sub
  rw [h,measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal
    (sub_nonneg.mpr z.2.2)] at hh
  linarith only [hh,show (z:ℝ) < 1 from hz]

theorem inBand_one (ha : Alternating f) (s : I) : inBand f 1 s = lowerTrace f s := by
  have eq : {l : I | (inDeg f (l,s):ℝ) = 1} =ᵐ[volume] Iic (lowerTrace f s) := by
    filter_upwards [volume.ae_ne (lowerTrace f s)] with l hl
    exact ⟨fun h => le_lowerTrace_of_inDeg_one ha h,
      fun h => inDeg_one_of_lt ha (lt_of_le_of_ne h hl)⟩
  rw [inBand,measureReal_congr eq,measureReal_def,unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (lowerTrace f s).2.1]

theorem outBand_zero (ha : Alternating f) (s : I) :
    outBand f 0 s = 1-(upperTrace f s:ℝ) := by
  have eq : {l : I | (outDeg f (s,l):ℝ) = 0} =ᵐ[volume] Ici (upperTrace f s) := by
    filter_upwards [volume.ae_ne (upperTrace f s)] with l hl
    exact ⟨fun h => le_of_outDeg_zero ha h,
      fun h => after_zero_above ha (lt_of_le_of_ne h hl.symm) 0⟩
  rw [outBand,measureReal_congr eq,measureReal_def,unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f s).2.2)]

theorem inverseD_ae (ha : Alternating f) :
    inverseD f =ᵐ[volume] inverseTrace f := by
  have e : ∀ᵐ p : I × I, upperTrace f p.1 ≠ p.2 := by
    have m : MeasurableSet {p : I × I | upperTrace f p.1 ≠ p.2} :=
      (measurableSet_eq_fun ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd).compl
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m]
    exact Eventually.of_forall fun x => (volume.ae_ne _).mono fun _ he => he.symm
  have w : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a] with i hi
  apply measureReal_congr
  filter_upwards [hi] with j hj
  exact ⟨fun h => le_of_outDeg_zero ha h,
    fun h => after_zero_above ha (lt_of_le_of_ne h hj) 0⟩

#print axioms inBand_one
#print axioms outBand_zero
#print axioms inverseD_ae
end Colouring.Continuum
