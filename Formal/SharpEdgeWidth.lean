module

public import SharpDualEdge

@[expose] public section


/-! P07. The positive endpoint tail forces a lower bound for
the width mass above b. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma initial_split {g : I → ℝ} (hg : Integrable g volume) {x y : I} (hx : x ≤ y) :
    (∫ i in Iio y, g i) = (∫ i in Iio x, g i) + ∫ i in Ioo x y, g i := by
  have he : Iio y =ᵐ[volume] Iio x ∪ Ioo x y := by
    filter_upwards [volume.ae_ne x] with z hz
    exact ⟨fun h => hz.lt_or_gt.imp id (fun e => ⟨e,h⟩),
      fun h => h.elim (fun l => lt_of_lt_of_le l hx) (fun u => u.2)⟩
  have hd : Disjoint (Iio x) (Ioo x y) := disjoint_left.mpr fun _ l r => r.1.not_gt l
  rw [setIntegral_congr_set he,setIntegral_union hd measurableSet_Ioo hg.integrableOn hg.integrableOn]

lemma projection_area (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    (q f-bCut f)*(upperCut f-q f) ≤ area f ∧ area f < (q f-bCut f)*u f := by
  have he : bRank f < lowerCut f := hv
  constructor
  · have hh : 0 ≤ ∫ i in Iio (bRank f), width f i := by
      apply setIntegral_nonneg_ae measurableSet_Iio
      filter_upwards [width_range h.meas h.alt h.min] with i hi
      exact fun hi' => (hi (lt_trans hi' he)).1
    have hg : (∫ _ in Ioo (bRank f) (lowerCut f), upperCut f-q f) ≤
        ∫ i in Ioo (bRank f) (lowerCut f), width f i := by
      apply setIntegral_mono_on_ae (integrable_const _) (width_int h.meas h.alt).integrableOn
        measurableSet_Ioo
      filter_upwards [width_trace h.meas h.alt h.min] with i hi
      intro hx
      rw [hi hx.2]
      exact sub_le_sub ((upper_le_plateau f).trans (projection_rank h.meas h.alt h.min hn
        ((min_le_right _ _).trans_lt hx.1))) le_rfl
    rw [setIntegral_const,smul_eq_mul,massIoo he.le] at hg
    unfold area
    rw [initial_split (width_int h.meas h.alt) he.le]
    exact hg.trans (le_add_of_nonneg_left hh)
  have he' := s_id h
  rw [projection_overflow h hn hu hv,sub_zero] at he'
  linarith only [he',mul_lt_mul_of_pos_right (projection_width h hn hu hv) (upos h)]

lemma projection_gap_fraction (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    let α := (q f-bCut f)/q f
    let P := (upperCut f-q f)/u f
    Sharp.cutBound (t f/q f) ≤ α*(1-α)*(1-P)+
      (t f/q f)*(α*(1-r₀ f)+s₀ f*(r₀ f-α)) := by
  obtain ⟨hl,hr,he⟩ := projection_charge h hn hu hv
  rw [projection_overflow h hn hu hv,add_zero] at he
  have h₀ := nonneg_of_mul_nonneg_right ((qt h).2.2.2.2.2.trans he) hl
  have h₁ := he.trans (mul_le_mul_of_nonneg_right hr h₀)
  have hq := qpos h
  have hU := upos h
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos hq) hU)
  have hu' : aCut f-t f = u f-(upperCut f-q f) := by unfold aCut u; ring
  rw [hu'] at h₁
  unfold z₀ at h₁
  refine (projection_base h).trans ((add_le_add (projection_product h) h₁).trans_eq ?_)
  field_simp
  ring

lemma projection_small (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    area (flipOuter f) < (aCut f-t f)*(t f/2-(upperCut f-q f)) := by
  let α := (q f-bCut f)/q f
  let P := (upperCut f-q f)/u f
  have hq := qpos h
  have ht := tpos h
  have hU := upos h
  have hP : 0 ≤ P := div_nonneg (sub_nonneg.mpr (upper_cut_ge h.meas h.alt h.min)) hU.le
  have eq : aCut f-t f = u f-(upperCut f-q f) := by unfold aCut u; ring
  have hP' : P ≤ 1 := (div_le_one hU).mpr (by linarith only [eq,hu])
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr hv.le) hq.le
  have ha' : α ≤ 1 := (div_le_one hq).mpr (sub_le_self _ (bCut_box _).1)
  have hm := s_id h
  have ho := projection_overflow h hn hu hv
  rw [ho,sub_zero] at hm
  have hr : α*P ≤ s₀ f := by
    unfold α P
    field_simp
    linarith only [hm,(projection_area h hn hu hv).1]
  have hr' : s₀ f ≤ α := (le_div_iff₀ hq).mpr (by linarith only [projection_width h hn hu hv])
  have hh := (projection_hyp h).edge ha ha' hP hP' hr hr' (projection_gap_fraction h hn hu hv)
  have hg := r_id h
  rw [T₀,ho,sub_zero] at hg
  have h₀ : u f < 0.735*(q f+t f) := by
    linarith only [h.cuts.2.2.2.1,h.cuts.2.2.2.2.1]
  have h₁ : 1 ≤ 0.735*(1+t f/q f)/(t f/q f)*t f/u f := by
    field_simp
    linarith only [h₀]
  have h₂ : (1-P)*(1/2-0.735*(1+t f/q f)/(t f/q f)*P)*(t f*u f) ≤
      (aCut f-t f)*(t f/2-(upperCut f-q f)) := by
    have hv' : (upperCut f-q f) = P*u f := (div_mul_cancel₀ _ hU.ne').symm
    rw [eq,hv']
    have hh' := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hP (sub_nonneg.mpr hP'))
    have hc := mul_le_mul_of_nonneg_right hh' (mul_nonneg hU.le hU.le)
    field_simp at hc ⊢
    linarith only [hc]
  exact (hg.trans_lt (by linarith only [mul_lt_mul_of_pos_right hh (mul_pos ht hU)])).trans_le h₂

#print axioms projection_small
end Colouring.Continuum
