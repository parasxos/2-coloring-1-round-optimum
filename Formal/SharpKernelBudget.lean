module

public import SharpKernelSquare
public import SharpKernelScalar

@[expose] public section


/-! P16. The signed central estimate, before adding the estimate
of the lower objective, supplies the needed upper charge directly. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint

open ZPlateau Hessian Intermediate
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem area_below : (∫ x in Iio (bRank f), width f x) = 0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [a.common.flat,width_trace a.common.meas a.common.alt a.common.opt] with x hx hw hl
  rw [hw (lt_of_lt_of_le hl a.common.leL),hx hl]
  exact sub_self _

theorem area_above : (∫ x in Ioo (bRank f) (lowerCut f), width f x) = area f := by
  have he : area f = (∫ x in Iio (bRank f), width f x) +
      (∫ x in Ioo (bRank f) (lowerCut f), width f x) :=
    initial_split (width_int a.common.meas a.common.alt) a.common.leL
  rw [a.area_below,zero_add] at he
  exact he.symm

theorem end_gain : endGain f = u f*(q f-bCut f)-area f := by rw [endGain,a.area_above]

theorem top_charge :
    H f ≤ bCut f*(u f*(q f-t f-bCut f)+area (flipOuter f)-area f) := by
  have h := a.active.sel
  have hn := a.active.proj.positive
  obtain ⟨hl,hr⟩ := a.active.proj.orient
  have h₀ : d f = 0 := by
    have hg : upperCut f < (edge f:ℝ) := show upperCut f < 1-t f from lt_sub_comm.mp hl
    unfold d tailWidth
    rw [upper_after_cut h.alt hg,show ((1:I):ℝ) = 1 from rfl,sub_self]
  have h₁ := normal_right h.meas h.alt h.min hn (Or.inl hl.le)
  rw [h₀,zero_mul] at h₁
  have h₂ := projection_central h hn hl hr
  have h₃ := projection_low_tail h hn hl hr
  rw [Y_clip h,T₀,projection_overflow h hn hl hr,sub_zero,a.area_below] at h₂
  rw [a.area_above] at h₃
  linarith only [h.identity,decomposition h,h₁,h₂,h₃]

theorem top_gap :
    t f+bCut f-(q f-bCut f) ≤ q f-t f + 2*(area (flipOuter f)/u f) := by
  have he : 0 ≤ u f*(q f-t f-bCut f)+area (flipOuter f)-area f :=
    nonneg_of_mul_nonneg_right ((qt a.active.sel).2.2.2.2.2.trans a.top_charge) a.active.bpos
  have hu : bCut f-(q f-t f) ≤ area (flipOuter f)/u f := by
    rw [le_div_iff₀ (upos a.active.sel)]
    linarith only [he,area_nonneg a.common.meas a.common.alt a.common.opt]
  linarith only [hu]

theorem area_cap : area f/u f ≤ 0.046*(q f-bCut f) := by
  have d := a.active.proj.budgets a.active.sel
  have h₁ : 0.954*(u f*(t f+bCut f)*(q f-bCut f)) < j f+H f :=
    (mul_le_mul_of_nonneg_left d.cut_le (by norm_num : (0:ℝ) ≤ 0.954)).trans_lt d.mass_bound
  have h₂ := a.active.proj.total_tail
  rw [a.area_above] at h₂
  rw [div_le_iff₀ d.up]
  apply le_of_mul_le_mul_left _ (add_pos d.tp d.bpo)
  linarith only [h₁,h₂]

theorem budget {L : ℝ} (hp : 0 ≤ L) (hb : L ≤ q f-t f) (hl : L ≤ 1.246*(area f/u f)) :
    Sharp.ScalarTail (t f+bCut f) (q f-bCut f) (u f) (area f/u f) (area (flipOuter f)/u f)
      (hessianCost f) (q f-t f) L := by
  have d := a.active.proj.budgets a.active.sel
  have h := a.active.sel
  obtain ⟨hw,hw',hz,_,_⟩ := a.scalar
  refine ⟨hw,hw',hz,d.room,h.cuts.2.2.2.1,by linarith only [d.sum],sub_pos.mpr d.order,
    a.top_gap,?_,?_,a.area_cap,?_,hp,hb,hl⟩
  · have hh := a.active.proj.total_tail
    rw [a.area_above] at hh
    have he : (t f+bCut f)*u f*(area f/u f) = (t f+bCut f)*area f := by
      field_simp [d.up.ne']
    linarith only [d.kv,hh,he]
  · have hh := projection_sum h a.active.proj.positive d.apo d.bq
    rw [a.area_above] at hh
    have he : (q f-bCut f)*u f*(area (flipOuter f)/u f) = (q f-bCut f)*area (flipOuter f) := by
      field_simp [d.up.ne']
    have hv : 0.88*(q f-bCut f) ≤ q f-bCut f-area f/u f := by
      linarith only [a.area_cap,hz]
    linarith only [d.kv,hh,he,mul_le_mul_of_nonneg_right hv d.Bp,
      mul_nonneg (add_pos d.tp d.bpo).le d.Ap]
  · have hh := a.active.proj.total_tail
    rw [a.area_above] at hh
    rw [hessianCost,a.end_gain]
    linarith only [hh,mul_nonneg (show 0 ≤ 3*(t f+bCut f)-1 by linarith only [hw]) d.Ap]

#print axioms budget
end Colouring.Continuum.Endpoint
