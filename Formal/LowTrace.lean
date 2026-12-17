module

public import LowAverage

@[expose] public section


/-! P12. Concentration at any interior low rank preserves both
upper traces. The bottom sign then determines the low center bit. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow

variable {f : Rule} {s i : I} (h : FlatLow f s)
include h

lemma short : s < 1 := by
  apply h.leL.trans_lt
  exact (show (lowerCut f:ℝ) < 1 by linarith only [h.gap,(lowerCut (flipOuter f)).2.1])

lemma fixed {x : I} (hi : 0 < i) (hs : i < s) (hx : 0 < x) :
    upperTrace f (plug s i x) = upperTrace f x := by
  unfold plug
  split
  · rename_i he
    rw [h.trace hi hs,h.trace hx he.2]
  rfl

theorem upper_same (hi : 0 < i) (hs : i < s) {x : I} (hx : 0 < x) :
    upperTrace (test f s i) x = upperTrace f x := by
  have hh : s ≤ upperTrace f x := h.leL.trans (lowerCut_le_upperTrace f hx)
  apply le_antisymm
  · by_contra! e
    obtain ⟨y,hy,hy'⟩ := exists_between e
    obtain ⟨z,hz⟩ := lt_iSup_iff.mp hy'
    obtain ⟨hz',hz''⟩ := lt_iSup_iff.mp hz
    have hu := bit_of_lt (test_alt h.alt s i) hz''
    change f (plug s i x,plug s i y,plug s i z) = true at hu
    rw [show plug s i y = y from ite_eq_right fun e => (hh.trans_lt hy).not_gt e.2] at hu
    have zm : plug s i z < 1 := by unfold plug; split; exact hs.trans h.short; exact hz'
    exact hy.not_ge ((threshold_of_bit h.alt hu).trans
      ((threshold_le_upperTrace _ _ zm).trans_eq (h.fixed hi hs hx)))
  · by_contra! e
    obtain ⟨y,hy,hy'⟩ := exists_between e
    have hy'' : plug s i y < upperTrace f (plug s i x) := by
      rw [h.fixed hi hs hx]
      unfold plug; split; exact hs.trans_le hh; exact hy'
    obtain ⟨z,hz⟩ := lt_iSup_iff.mp hy''
    obtain ⟨hz',hz''⟩ := lt_iSup_iff.mp hz
    have hz₀ : plug s i (max z s) = max z s := ite_eq_right fun e =>
      (le_max_right z s).not_gt e.2
    have he : test f s i (x,y,max z s) = true := by
      unfold test; dsimp only; rw [hz₀]
      exact Bool.le_iff_imp.mp (h.alt le_rfl le_rfl (le_max_left z s)) (bit_of_lt h.alt hz'')
    exact hy.not_ge ((threshold_of_bit (test_alt h.alt s i) he).trans
      (threshold_le_upperTrace _ _ (max_lt hz' h.short)))

lemma same_cut (hi : 0 < i) (hs : i < s) :
    lowerCut (test f s i) = lowerCut f := by
  unfold lowerCut
  exact iInf_congr fun _ => iInf_congr fun hx => h.upper_same hi hs hx

lemma weights (hi : 0 < i) (hs : i < s) (hm : Minimal 0 (test f s i)) :
    wL (test f s i) =ᵐ[volume] wL f := by
  filter_upwards [weight_bounds h.meas h.alt h.opt,
    weight_bounds (test_meas h.meas s i) (test_alt h.alt s i) hm,
    volume.ae_ne (0:I),volume.ae_ne (lowerCut f)] with x hw hw' hx hn
  rw [h.same_cut hi hs] at hw'
  rcases hn.lt_or_gt with l|l
  · rw [hw.2 l,hw'.2 l,h.upper_same hi hs (lt_of_le_of_ne x.2.1 hx.symm)]
  rw [wL_above h.alt l,wL_above (test_alt h.alt s i) ((h.same_cut hi hs).trans_lt l)]

theorem positive (hi : 0 < i) (hs : i < s) (hm : Minimal 0 (test f s i)) :
    ∀ᵐ p : I × I, 0 < threshold (test f s i) p ↔ 0 < threshold f p := by
  have he {g : Rule} (hg : Measurable g) (ha : Alternating g) (ho : Minimal 0 g) :
      ∀ᵐ p : I × I, 0 < threshold g p ↔ wL g p.2 + wR g p.1 < 1 :=
    low_sign hg ha (by simpa only [zero_div,sub_zero] using strict_response hg ho)
  have he' : wL (flipOuter (test f s i)) =ᵐ[volume] wL (flipOuter f) :=
    h.flip.weights hi hs (flipOuter_minimal (test_meas h.meas _ _) hm)
  filter_upwards [he h.meas h.alt h.opt,he (test_meas h.meas s i) (test_alt h.alt s i) hm,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae he',
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (h.weights hi hs hm)] with p hp hp' hx hy
  rw [hp,hp',wR_eq,wR_eq,hx,hy]

#print axioms upper_same
#print axioms positive
end Colouring.Continuum.FlatLow
