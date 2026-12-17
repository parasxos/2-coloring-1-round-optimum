module

public import ZeroCuts
public import ZeroSign

@[expose] public section


/-! Z01 for a compressed minimizer. The open-side hypotheses remove
dependence on the endpoint convention of the original decoder. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

def band : I := ⟨0.0088,by constructor <;> norm_num⟩

lemma Minimal.corner (h : Minimal 0 f) (hf : Measurable f) (ha : Alternating f) :
    ∃ p : I × I, band < p.1 ∧ band < p.2 ∧ threshold f p = 0 ∧
      0 < 1-(upperTrace f p.2:ℝ)-upperTrace (flipOuter f) p.1 := by
  by_contra hn
  have hj := h.bottom_gain hf
  rw [bottom_excess hf ha h] at hj
  let L : Set (I × I) := Iic band ×ˢ univ
  let R : Set (I × I) := univ ×ˢ Iic band
  have hb : volume.real (Iic band) = 0.0088 := by
    rw [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal band.2.1]
    rfl
  have hl : MeasurableSet L := measurableSet_Iic.prod MeasurableSet.univ
  have hr : MeasurableSet R := MeasurableSet.univ.prod measurableSet_Iic
  have he : (∫ p, excessBottom f p) ≤ (∫ p, (L ∪ R).indicator (1 : I × I → ℝ) p) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => le_max_right _ _
    · exact (integrable_const _).indicator (hl.union hr)
    filter_upwards [contour_excess hf ha h] with p hp
    by_cases hm : p ∈ L ∪ R
    · rw [indicator_of_mem hm]
      change max _ _ ≤ (1:ℝ)
      exact max_le (by linarith [(upperTrace f p.2).2.1,(upperTrace (flipOuter f) p.1).2.1])
        zero_le_one
    rw [indicator_of_notMem hm]
    by_contra! hpos
    have hx : band < p.1 := lt_of_not_ge (fun e => hm (.inl ⟨e,mem_univ _⟩))
    have hy : band < p.2 := lt_of_not_ge (fun e => hm (.inr ⟨mem_univ _,e⟩))
    have hz : threshold f p = 0 := by
      by_contra hh
      have hb : B f p.1 p.2 = 1 :=
        indicator_of_mem (show (p.1,p.2) ∈ centerLow f from
          Or.inr (Or.inr (lt_of_le_of_ne (threshold f p).2.1 (Ne.symm hh)))) _
      rw [contour,hb] at hp
      linarith
    exact hn ⟨p,hx,hy,hz,(lt_max_iff.mp hpos).resolve_right (lt_irrefl _)⟩
  rw [integral_indicator_one (hl.union hr)] at he
  have hu := he.trans (measureReal_union_le L R)
  unfold L R at hu
  rw [Tree.vprod,Tree.vprod,hb,probReal_univ] at hu
  linarith

def bands (f : Rule) : Prop :=
  (∀ x y z : I, x ≤ band → z ≤ band → 0 < y → f (x,y,z) = false) ∧
  (∀ x y z : I, 0 < x → y ≤ band → σ band ≤ z → f (x,y,z) = true) ∧
  (∀ x y z : I, x ≤ band → σ band ≤ y → z < 1 → f (x,y,z) = false)

theorem Minimal.bands (h : Minimal 0 f) (hf : Measurable f) (ha : Alternating f) :
    Continuum.bands f := by
  obtain ⟨p,hx,hy,hz,he⟩ := h.corner hf ha
  have hq := (h.cut_bounds hf ha).1
  have ht := (h.cut_bounds hf ha).2.1
  have hb : (band:ℝ) = 0.0088 := rfl
  have hq' : band < lowerCut f := show (band:ℝ) < _ by linarith
  have hx' : 0 < p.1 := lt_of_le_of_lt band.2.1 hx
  have hv : (lowerCut (flipOuter f):ℝ) ≤ upperTrace (flipOuter f) p.1 :=
    lowerCut_le_upperTrace _ hx'
  have hu : upperTrace f p.2 < σ band := show (upperTrace f p.2:ℝ) < 1-(band:ℝ) by linarith
  refine ⟨?_,?_,?_⟩
  · intro x y z h1 h2 h3
    have e : threshold f (x,z) ≤ threshold f p :=
      threshold_mono ha (show (x,z) ≤ p from ⟨h1.trans hx.le,h2.trans hy.le⟩)
    cases e' : f (x,y,z)
    · rfl
    · exact ((threshold_pos ha h3 e').not_ge (e.trans_eq hz)).elim
  · intro x y z h1 h2 h3
    have hm : volume (Ioo band (min (lowerCut f) p.2) ×ˢ Ioo (upperTrace f p.2) (σ band)) ≠ 0 := by
      rw [Measure.volume_eq_prod,Measure.prod_prod,unitInterval.volume_Ioo,unitInterval.volume_Ioo]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hq' hy))).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)).ne'
    obtain ⟨⟨b,w⟩,⟨⟨bl,bh⟩,⟨wl,wh⟩⟩,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
      (ae_restrict_of_ae (trace_pair hf ha h))
    have bb := lt_min_iff.mp bh
    have hw : b ≤ lowerTrace f w :=
      e.2 (trace_below_cut hf ha h bb.1) ((upperTrace_mono ha bb.2.le).trans_lt wl)
    exact bit_of_lt ha ((((h2.trans_lt bl).trans_le hw).trans_le
      (lowerTrace_mono ha (wh.le.trans h3))).trans_le (iInf_le_of_le x (iInf_le_of_le h1 le_rfl)))
  · intro x y z h1 h2 h3
    have hv := ((threshold_le_upperTrace f x h3).trans
      (upperTrace_mono ha (h1.trans hy.le))).trans_lt hu
    cases e : f (x,y,z)
    · rfl
    · exact (hv.not_ge (h2.trans (threshold_of_bit ha e))).elim

end Colouring.Continuum
#print axioms Colouring.Continuum.Minimal.bands
