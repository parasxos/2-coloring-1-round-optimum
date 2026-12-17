module

public import StrictResetPay

@[expose] public section


/-! A09. Exact comparison against a nearly full column of the
reflected residual. A small excess incoming mass costs at most itself. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ResetData
open Hessian
variable {g : Rule} {J : Set I} {i j y r t : I}

lemma length (r : I) : volume.real (Ioi r) = 1-(r:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)]

lemma price_transfer (hg : Measurable g)
    (hin : ∀ᵐ x:I, (r<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → r<x ∨ x∈J))
    (he : ∀ᵐ x, x ∈ J → N g x i = N g x y) :
    pay g i j (Ioi r) (Ioi t) - K g i j =
      pay g y j (Ioi r) (Ioi t) - pay g y j (inc g i j) (outSet g i j) := by
  have ha := inc_meas hg i j
  have eq : (∫ x in inc g i j, N g x i) - (∫ x in Ioi r, N g x i) =
      (∫ x in inc g i j, N g x y) - (∫ x in Ioi r, N g x y) := by
    rw [← integral_indicator ha,← integral_indicator measurableSet_Ioi,
      ← integral_indicator ha,← integral_indicator measurableSet_Ioi,
      ← integral_sub ((n_int hg i).indicator ha) ((n_int hg i).indicator measurableSet_Ioi),
      ← integral_sub ((n_int hg y).indicator ha) ((n_int hg y).indicator measurableSet_Ioi)]
    apply integral_congr_ae
    filter_upwards [hin,he] with x hx h'
    by_cases h : x ∈ Ioi r
    · rw [indicator_of_mem h,indicator_of_mem h,
        indicator_of_mem (show x ∈ inc g i j from hx.1 h),
        indicator_of_mem (show x ∈ inc g i j from hx.1 h),sub_self,sub_self]
    rw [indicator_of_notMem h,indicator_of_notMem h]
    by_cases h'' : x ∈ inc g i j
    · rw [indicator_of_mem h'',indicator_of_mem h'',h' ((hx.2 h'').resolve_left h)]
    rw [indicator_of_notMem h'',indicator_of_notMem h'']
  rw [← pay_orig hg]
  unfold pay
  linarith only [eq]

lemma approximate (hg : Measurable g)
    (hin : ∀ᵐ x:I, (r<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → r<x ∨ x∈J))
    (hout : ∀ᵐ z:I, g (i,j,z) = true → t<z)
    (hd : ∀ᵐ z, t<z → D g j z ≤ (r:ℝ)) :
    1-(r:ℝ)-N g i j ≤ pay g i j (Ioi r) (Ioi t) - K g i j := by
  have hs : Ioi r ≤ᵐ[volume] inc g i j := hin.mono fun _ h => h.1
  have hh : outSet g i j ≤ᵐ[volume] Ioi t := hout
  have h₁ : (∫ x in Ioi r, N g x i) ≤ (∫ x in inc g i j, N g x i) :=
    setIntegral_mono_set (n_int hg i).integrableOn
      (Eventually.of_forall fun _ => measureReal_nonneg) hs
  have h₂ : (∫ z in outSet g i j, (r:ℝ)-D g j z) ≤ (∫ z in Ioi t, (r:ℝ)-D g j z) :=
    setIntegral_mono_set ((integrable_const _).sub (d_int hg j)).integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (hd.mono fun _ h l => sub_nonneg.mpr (h l))) hh
  rw [integral_sub (integrable_const _) (d_int hg j).integrableOn,
    integral_sub (integrable_const _) (d_int hg j).integrableOn,
    setIntegral_const,smul_eq_mul,setIntegral_const,smul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (len_ae hs)
    (show 0 ≤ volume.real (outSet g i j) from measureReal_nonneg)
  rw [← pay_orig hg,pay,pay]
  change 1-(r:ℝ)-volume.real (inc g i j) ≤ _
  rw [length r] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

#print axioms approximate
end Colouring.Continuum.ResetData
