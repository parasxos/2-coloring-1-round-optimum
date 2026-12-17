module

public import SharpDualTrace

@[expose] public section


/-! P06. The true cut lengths of the reflected complement. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

lemma dualSwap_q (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (lowerCut (dualSwap f):ℝ) = 1-upperCut f := by
  have he := dualSwap_upper hf ha h
  have hm := dualSwap_alt ha
  apply le_antisymm
  · by_contra! h'
    obtain ⟨v,hv,hv',_⟩ := regular_between (sub_nonneg.mpr (lowerCut (dualSwap f)).2.2)
      (sub_lt_comm.mp h') (upperCut_box f).2
      (show ∀ᵐ _ : I, True from Eventually.of_forall fun _ => trivial)
    obtain ⟨x,hx,he'⟩ := high_hit (upper_before_cut ha hv') he
    have hu : (0:I) < σ x := show (0:ℝ) < 1-(x:ℝ) from sub_pos.mpr hx.2
    have hl : (lowerCut (dualSwap f):ℝ) ≤ upperTrace (dualSwap f) (σ x) :=
      lowerCut_le_upperTrace _ hu
    linarith only [hl,hv,he',le_inverseTrace ha hx.1.le]
  · let c : I := ⟨1-upperCut f,sub_nonneg.mpr (upperCut_box _).2,
      sub_le_self _ (upperCut_box _).1⟩
    change c ≤ lowerCut (dualSwap f)
    apply le_iInf; intro z; apply le_iInf; intro hz
    have h₀ : σ z < 1 := show 1 - (z:ℝ) < 1 from sub_lt_self _ hz
    obtain ⟨x,hx,he'⟩ := high_hit h₀ he
    have h₁ : σ x ≤ z := by
      rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]; exact hx.1.le
    refine le_trans ?_ (upperTrace_mono hm h₁)
    change 1-upperCut f ≤ (upperTrace (dualSwap f) (σ x):ℝ)
    rw [he']
    exact sub_le_sub_left (le_upper_cut hx.2) _

lemma dualSwap_L (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    upperCut (dualSwap f) = 1-(lowerCut f:ℝ) := by
  have e : σ ⁻¹' {x | upperTrace (dualSwap f) x < 1} =ᵐ[volume] Ioi (lowerCut f) := by
    filter_upwards [dualSwap_upper hf ha h,volume.ae_ne (lowerCut f)] with y hy hn
    change upperTrace (dualSwap f) (σ y) < 1 ↔ lowerCut f < y
    rcases hn.lt_or_gt with h'|h'
    · have h₀ : inverseTrace f y = 0 := inverse_zero h'
      exact iff_of_false (fun he => by
        linarith only [hy,h₀,show (upperTrace (dualSwap f) (σ y):ℝ) < 1 from he]) h'.not_gt
    exact iff_of_true (show (upperTrace (dualSwap f) (σ y):ℝ) < 1 by
      linarith only [hy,positive_inverse ha h']) h'
  have hm : MeasurableSet {x | upperTrace (dualSwap f) x < 1} :=
    measurableSet_lt (upperTrace_mono (dualSwap_alt ha)).measurable measurable_const
  have hh := measureReal_congr e
  rw [unitInterval.measurePreserving_symm.measureReal_preimage hm.nullMeasurableSet,
    measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut f).2.2)] at hh
  exact hh

lemma dualSwap_plateau (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {z : I} (hz : bCut f < (z:ℝ)) (hz' : z ≤ lowerCut f)
    (hv : (upperTrace f z:ℝ) + t f < 1) :
    plateauCut (dualSwap f) < upperCut (flipOuter f) := by
  obtain ⟨δ,y,hd,hy,hy',hk⟩ := zero_column hf ha h (bCut_box f).1 hz hv
  have he := flip_threshold hf ha h
  rw [Measure.volume_eq_prod] at he
  have ht : (0:I) < lowerCut (flipOuter f) :=
    show (0:ℝ) < _ by linarith only [(h.cut_bounds hf ha).2.1]
  obtain ⟨x,hx,he'⟩ := low_hit (lt_min hd ht) (Measure.ae_ae_of_ae_prod he)
  obtain ⟨w,hw,hw',hu⟩ := regular_between (bCut_box f).1 hy y.2.2 he'
  have h₀ : threshold f (x,w) = 0 :=
    le_antisymm ((threshold_mono ha (show (x,w) ≤ (δ,y) from
      ⟨(lt_min_iff.mp hx.2).1.le,hw'.le⟩)).trans_eq hk) (threshold f _).2.1
  have hl : inverseTrace f w = 0 :=
    inverse_zero ((show w < y from hw').trans (hy'.trans_le hz'))
  have hr : inverseTrace (flipOuter f) x = 0 := inverse_zero (lt_min_iff.mp hx.2).2
  change (threshold (flipTies f) (x,w):ℝ) =
    max (threshold f (x,w):ℝ) (max (inverseTrace f w) (inverseTrace (flipOuter f) x)) at hu
  simp only [h₀,hl,hr,max_self,show ((0:I):ℝ) = 0 from rfl] at hu
  have hh : (threshold (dualSwap f) (σ w,σ x):ℝ) = 1 := by
    rw [dualSwap_threshold hf,unitInterval.symm_symm,unitInterval.symm_symm,hu,sub_zero]
  have h₁ : plateauCut (dualSwap f) ≤ (σ w:ℝ) := by
    by_contra! hn
    have hh' : σ x < 1 := show 1 - (x:ℝ) < 1 from sub_lt_self _ hx.1
    exact (plateau_before_cut (dualSwap_alt ha) hn _ hh').ne (Subtype.ext hh)
  exact h₁.trans_lt (sub_lt_comm.mp hw)

#print axioms dualSwap_q
#print axioms dualSwap_L
#print axioms dualSwap_plateau
end Colouring.Continuum
