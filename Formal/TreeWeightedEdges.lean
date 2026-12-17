module

public import TreeWeightedInverse
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}


/-! W10. The two upper cuts may differ from the actual projections. -/

theorem upper_start (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hp:0<r) (hpin:Pinned f r) : q f≤upperCut f := by
  by_contra! h
  obtain ⟨x,hx,hx',he,hh⟩ := regular_between (upperCut_box f).1 h (lowerCut f).2.2
    ((support_of_pinned ha hp hpin).and (select_row ha hs hp))
  have hv := he hx'
  rw [hh hx',tailWidth,upper_after_cut ha hx] at hv
  exact (lt_irrefl _ (show (0:ℝ)<0 by simpa using hv)).elim

theorem upper_area (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hl:q f≤upperCut f) :
    (q f-r-topLength (flipOuter f))*(plateauCut f-q f) ≤ total f := by
  have he := hl.trans (upper_le_plateau f)
  rcases le_or_gt (q f) ((r:ℝ)+topLength (flipOuter f)) with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (sub_nonneg.mpr he)).trans (total_nonneg f)
  let y:I := ⟨(r:ℝ)+topLength (flipOuter f),add_nonneg r.2.1
    (sub_nonneg.mpr (upperCut_box _).2),h.le.trans (lowerCut f).2.2⟩
  have hh : (∫ _ in Ioo y (lowerCut f),plateauCut f-q f)≤∫ x in Iio (lowerCut f),rise f x := by
    refine le_trans (b:=∫ x in Ioo y (lowerCut f),rise f x) ?_ ?_
    · refine setIntegral_mono_on (integrable_const _) (rise_int ha).integrableOn measurableSet_Ioo ?_
      intro x hx
      exact sub_le_sub_right (top_projection hf ha hs hx.1) _
    exact setIntegral_mono_set (rise_int ha).integrableOn
      (ae_restrict_of_ae ((volume.ae_ne (0:I)).mono fun x hz => rise_pos f (lt_of_le_of_ne x.2.1 hz.symm)))
      (Eventually.of_forall fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul,massIoo (show y ≤ lowerCut f from h.le)] at hh
  rw [show q f-r-topLength (flipOuter f)=(lowerCut f:ℝ)-y by exact sub_sub _ _ _]
  exact hh

lemma cap_projected (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hn:volume {p|threshold f p=1}≠0) (hl:q f≤upperCut f) {P:ℝ}
    (hb:∀ᵐ x:I,lowerCut f<x → tailWidth f x ≤P)
    (h:q f-r<plateauLength (flipOuter f)) : plateauLength f≤P := by
  have hu : q f < (r:ℝ)+topLength (flipOuter f) := by
    unfold plateauLength at h
    unfold topLength
    linarith only [h,upper_le_plateau (flipOuter f)]
  have hw := hl.trans_lt (upperCut_lt ha hn)
  obtain ⟨x,hx,hx',he⟩ := regular_between (lowerCut f).2.1 (lt_min hw hu) (min_le_left _ _) hb
  have h₀ : (upperTrace f x:ℝ)≤plateauCut f := by
    by_contra! h
    obtain ⟨y,hy,hy',hi⟩ := regular_between (plateauCut_box f).1 h (upperTrace f x).2.2
      (inv_limits hf ha hs)
    exact hy'.not_ge (le_of_lt_inverseTrace ha ((lt_min_iff.mp hx').2.trans_le (hi.2 hy)))
  exact (sub_le_sub_left h₀ 1).trans (he hx)

#print axioms upper_start
#print axioms upper_area
#print axioms cap_projected
end Colouring.Continuum.WeightedLayer
