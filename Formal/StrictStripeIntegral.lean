module

public import StrictStripeKept

@[expose] public section


/-! A03. Integrate the signed balance along the ranked child shells.
All constants are exact rationals. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian Child
variable {f : Rule} {q w v b y : I}

def start : I := ⟨0.7,by norm_num,by norm_num⟩
def stop : I := ⟨0.735,by norm_num,by norm_num⟩

lemma id_bd : Bounded (fun v:I => (v:ℝ)) := Bounded.unit measurable_subtype_coe (fun v => v.2)

lemma toll_bd : Bounded toll :=
  Bounded.unit ((measurable_const.sub measurable_subtype_coe).max measurable_const)
    (fun v => ⟨le_max_right _ _,max_le ((sub_le_self _ v.2.1).trans (by norm_num)) zero_le_one⟩)

lemma balance_bd (hf : Measurable f) (q w b y : I) : Bounded (balance f q w b y) :=
  (((((((Bounded.const _).add id_bd).sub (Bounded.const 1)).sub (kept_bd hf b y)).sub
    ((Bounded.const 10).mul (paid_bd hf w y))).sub ((Bounded.const 3.7).mul toll_bd))).sub
      (Bounded.const _)

lemma balance_sum (hf : Measurable f) (ha : Alternating f)
    (hw : 0.365 < (w:ℝ)) (hwq : w ≤ q) (hq' : (q:ℝ)<0.375)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ)) (hd : D f b y ≤ 1-(w:ℝ)) :
    (∫ v in Ioc start 1, balance f q w b y v) ≤ 730*highLoss f q (1-2*(q:ℝ)) := by
  let s := 1-(q:ℝ)
  let k := 1-2*(q:ℝ)
  have hr : 0.3 < s := by unfold s; linarith
  have hs : 0<s := by linarith
  have hk : 0<k := by unfold k;linarith
  have hq : q < 1 := unitInterval.coe_lt_one.mp (sub_pos.mp hs)
  let r : I := ⟨0.3/s,by positivity, (div_le_one hs).mpr hr.le⟩
  have ht : r<1 := unitInterval.coe_lt_one.mp ((div_lt_one hs).mpr hr)
  have e : rank hq r = start := by
    apply Subtype.ext
    rw [rank_val]
    change 1-s*(0.3/s)=0.7
    rw [mul_div_cancel₀ _ hs.ne'];norm_num
  have z : rank hq 0 = 1 := by apply Subtype.ext; rw [rank_val];simp
  have he := rank_window hq (balance_bd hf q w b y).meas 0 r
  rw [e,z,← integral_Ico_eq_integral_Ioo,show Ico (0:I) r = Iio r from by
    ext x; exact and_iff_right x.2.1,← integral_Iic_eq_integral_Iio] at he
  rw [he,loss_scale hf hq]
  obtain ⟨i,u⟩ := raw_sum (inward_meas hf hq) (div_pos hk hs) ht
  have h : (∫ t in Iic r, balance f q w b y (rank hq t)) ≤
      ∫ t in Iic r, 730*penalty f hq t := by
    refine setIntegral_mono_on ((balance_bd hf q w b y).comp (rank_meas hq)).int.integrableOn
      ((i.const_mul (s^3)).const_mul _) measurableSet_Iic ?_
    intro t h
    have hv : 0.7 ≤ (rank hq t:ℝ) :=
      show start ≤ rank hq t from e.symm.trans_le ((rank_anti hq).antitone h)
    exact balance_bound hf ha hq hw hwq hq' hu hd (lt_of_le_of_lt h ht) hv
  unfold penalty at h
  rw [integral_const_mul,integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left h hs.le).trans ?_
  change s*(730*(s^3*_)) ≤ 730*(s^4*_)
  linarith only [mul_le_mul_of_nonneg_left u (pow_nonneg hs.le 4)]

lemma id_window (h : q≤v) :
    (∫ x in Ioc q v, (x:ℝ)) = ((v:ℝ)^2-(q:ℝ)^2)/2 := by
  have hs : Iic v \ Iic q = Ioc q v := by ext x; simp [and_comm]
  rw [← hs,setIntegral_sdiff measurableSet_Iic
    id_bd.int.integrableOn (Iic_subset_Iic.mpr h),first_moment,first_moment]
  ring

lemma toll_sum : (∫ x in Ioc start (1:I), toll x) = 0.0006125 := by
  let A := Ioc start stop
  have hs : A ⊆ Ioc start (1:I) := Ioc_subset_Ioc le_rfl stop.2.2
  have he : (∫ x in Ioc start (1:I), toll x) = ∫ x in A, 0.735-(x:ℝ) := by
    rw [← inter_eq_self_of_subset_right hs,← setIntegral_indicator (show MeasurableSet A from measurableSet_Ioc)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x h
    rcases le_or_gt x stop with k|k
    · rw [indicator_of_mem (show x ∈ A from ⟨h.1,k⟩),toll,max_eq_left (sub_nonneg.mpr (show (x:ℝ)≤0.735 from k))]
    rw [indicator_of_notMem (show x ∉ A from fun e => k.not_ge e.2),toll,
      max_eq_right (sub_nonpos.mpr (show 0.735≤(x:ℝ) from k.le))]
  have he' : start ≤ stop := show (0.7:ℝ) ≤ 0.735 by norm_num
  unfold A at he
  rw [he,integral_sub (integrable_const _) id_bd.int.integrableOn,setIntegral_const,smul_eq_mul,
    strip_mass he',id_window he']
  norm_num [stop,start]

#print axioms balance_sum
end Colouring.Continuum.Stripe
