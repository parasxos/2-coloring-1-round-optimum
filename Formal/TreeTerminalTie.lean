module

public import TreeTerminalEdge

@[expose] public section


/-! A lower estimate for the mean correction from flipping endpoint ties.
The inverse trace integral runs over the true smaller projection. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule} {e X m : I}

theorem all_exc (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (∫ x in Ioo (lowerCut f) 1, exc f x) = area f := by
  have hp : 0 ≤ u f := le_trans (by norm_num : (0:ℝ) ≤ 0.07072) (h.cut_bounds hf ha).2.2.le
  have hl : lowerCut f ≤ edge f := (show q f ≤ (edge f:ℝ) from
    sub_nonneg.mp (((u_edge f).symm.trans_ge hp)))
  have he : (∫ x in core f, exc f x) = area f-overflow f :=
    (cut_exc_eq hf ha h le_rfl).trans (clip_eq hf ha h)
  rw [split_interval (exc_int f) hl (show edge f ≤ 1 from (edge f).2.2),
    exc_eq ha,← core,he,sub_add_cancel]

private theorem extra_cost {d c b t x : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hx : 0 ≤ b-x) (hl : t ≤ d+c) :
    b*t-b*c-t*max x 0 ≤ d*(b-x) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left hl hb,mul_nonpos_of_nonneg_of_nonpos hd h]
  rw [max_eq_left h]
  linarith only [mul_le_mul_of_nonneg_right hl hx,mul_nonneg hc h]

theorem trace_cost (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (1-upperCut f)*q f*(upperCut f-q f) - (1-upperCut f)*area f - q f*upperExtra f ≤
      ∫ x, inverseTrace f x*(1-(upperTrace f x:ℝ)) := by
  let M : I := ⟨upperCut f,upperCut_box f⟩
  let S := Ioo (lowerCut f) M
  let r := fun i : I => max ((upperTrace f i:ℝ)-upperCut f) 0
  let b := 1-upperCut f
  have hp : 0 ≤ b := sub_nonneg.mpr (upperCut_box _).2
  have hq : 0 ≤ q f := (lowerCut f).2.1
  have hr : Integrable r volume :=
    ((int_unit (upperTrace_mono ha).measurable.subtype_val
      (fun i => (upperTrace f i).2)).sub (integrable_const _)).sup (integrable_const _)
  have he : (∫ x in S, exc f x) ≤ area f := by
    rw [← all_exc hf ha h]
    exact setIntegral_mono_set (exc_int _).integrableOn
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun _ hi => ⟨hi.1,hi.2.trans_le M.2.2⟩)
  have hx : (∫ x in S, r x) ≤ upperExtra f :=
    setIntegral_mono_set hr.integrableOn (Eventually.of_forall fun _ => le_max_right _ _)
      (Eventually.of_forall fun _ hi => hi.2)
  have hi := int_mul (mA f) (ma ha) (A_box f) (a_box f)
  have hm : (∫ x in S, b*q f - b*exc f x - q f*r x) ≤
      ∫ x, inverseTrace f x*(1-(upperTrace f x:ℝ)) := by
    apply le_trans _ (setIntegral_le_integral (s:=S) hi
      (Eventually.of_forall fun i => mul_nonneg (A_box f i).1 (a_box f i).1))
    refine setIntegral_mono
      ((((integrable_const _).sub ((exc_int _).const_mul b)).sub
        (hr.const_mul (q f))).integrableOn) hi.integrableOn ?_
    intro x
    have hv : b-((upperTrace f x:ℝ)-upperCut f) = 1-(upperTrace f x:ℝ) := by unfold b; ring
    have h₀ := extra_cost (A_box f x).1 (show 0 ≤ exc f x from measureReal_nonneg)
      hp (show 0 ≤ b-((upperTrace f x:ℝ)-upperCut f) by
        rw [hv]; exact (a_box f x).1) (lower_exc f x)
    rw [hv] at h₀
    exact h₀
  have hc : IntegrableOn (fun _ => b*q f) S volume := (integrable_const _).integrableOn
  have hd := ((exc_int f).const_mul b).integrableOn (s:=S)
  erw [integral_sub (hc.sub hd) (hr.const_mul (q f)).integrableOn,integral_sub hc hd,
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at hm
  have hs : volume.real S = upperCut f-q f :=
    massIoo (show lowerCut f ≤ M from upper_cut_ge hf ha h)
  rw [hs] at hm
  unfold b at hm hp
  linarith only [hm,mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hx hq]

theorem ProjectionEstimates.tie_bound (a : ProjectionEstimates f e X m)
    (hc : ∀ᵐ y : I, (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m) :
    j f + H f + (t f*bCut f*(1-bCut f-t f)-bCut f*area (flipOuter f)-
       t f*(bCut f-(1-(m:ℝ)))*((e:ℝ)-bCut f)) ≤ 2*j f := by
  have h := a.sel
  have hm := cost_ub h
  rw [flip_mean_inverses h.meas h.alt h.min] at hm
  have hz : 0 ≤ ∫ x, inverseTrace f x*(1-(upperTrace f x:ℝ)) :=
    integral_nonneg fun x => mul_nonneg (A_box f x).1 (a_box f x).1
  have ht := trace_cost (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  have he := mul_le_mul_of_nonneg_left (a.upper_extra hc) (tpos h).le
  unfold bCut t at he ⊢
  linarith only [hm,hz,ht,he]

#print axioms ProjectionEstimates.tie_bound
end Colouring.Continuum
