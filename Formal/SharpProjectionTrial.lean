module

public import SharpProjectionRight

@[expose] public section


/-! P06. A scalar form of the all-outgoing variation. We charge
the omitted portion of a final interval and bound the incoming
contribution by an integrated nonnegative error. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule}

lemma projection_trial (hf : Measurable f) (ha : Alternating f)
    {i j ξ : I} (hi : i < 1) (hj : j < 1)
    (ht : IncomingTest 1 (flipOuter f) (j,i)) :
    let D := (outDeg f (i,j):ℝ)
    inverseTrace (flipOuter f) ξ * (1-(ξ:ℝ)-D) ≤
      max (upperCut f-D) 0 + (1 - ∫ z, inverseTrace f z) - TopAxis.charge f i := by
  let D := (outDeg f (i,j):ℝ)
  let n := (inDeg f (i,j):ℝ)
  let A := fun z => bits f (z,i,j)
  let B := fun z => bits f (i,j,z)
  let N := fun z => (inDeg f (z,i):ℝ)
  let G := fun z => (outDeg f (j,z):ℝ)
  let v := inverseTrace (flipOuter f) ξ
  let W := (Iic ξ).indicator (fun _ => v)
  let m := max (upperCut f-D) 0
  have ma : Measurable A := (bits_meas hf).comp (show Measurable fun z => (z,i,j) by fun_prop)
  have mb : Measurable B := (bits_meas hf).comp (show Measurable fun z => (i,j,z) by fun_prop)
  have mn : Measurable N := (inDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const)
  have mg : Measurable G := (outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)
  have ia := PairStep.price_int ma (fun _ => bits_bounds _ _)
  have ib := PairStep.price_int mb (fun _ => bits_bounds _ _)
  have iN := PairStep.price_int mn (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have ig := PairStep.price_int mg (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have iA := PairStep.price_int (inverseTrace_mono f).measurable
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have iW : Integrable W volume := (integrable_const v).indicator measurableSet_Iic
  have iAN : Integrable (fun z => A z*N z) volume := PairStep.price_int (ma.mul mn) (fun _ =>
    ⟨mul_nonneg (bits_bounds f _).1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg (bits_bounds f _).2).trans measureReal_le_one⟩)
  have iBG : Integrable (fun z => B z*G z) volume := PairStep.price_int (mb.mul mg) (fun _ =>
    ⟨mul_nonneg (bits_bounds f _).1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg (bits_bounds f _).2).trans measureReal_le_one⟩)
  have hW : (∫ z, W z) = (ξ:ℝ)*v := by
    unfold W; rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,
      measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal ξ.2.1]
  have hA : (∫ z, A z) = n := by
    have hm : MeasurableSet {z | (z,i,j) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (z,i,j) by fun_prop)
    exact integral_indicator_one hm
  have hB : (∫ z, B z) = D := by
    have hm : MeasurableSet {z | (i,j,z) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (i,j,z) by fun_prop)
    exact integral_indicator_one hm
  have h₁ : (∫ z, v - v*B z - W z) ≤ ∫ z, 1 - B z - G z + B z*G z := by
    refine integral_mono_ae (((integrable_const _).sub (ib.const_mul _)).sub iW)
      ((((integrable_const _).sub ib).sub ig).add iBG) ?_
    filter_upwards [inverseD_ae (flipOuter_alt ha)] with z hz
    have hb : B z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hv : 0 ≤ v := measureReal_nonneg
    unfold W
    by_cases h : z ≤ ξ
    · rw [indicator_of_mem (show z ∈ Iic ξ from h)]
      have hg : G z ≤ 1 := measureReal_le_one
      linarith only [mul_nonneg hv hb.1,mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hg)]
    · rw [indicator_of_notMem (show z ∉ Iic ξ from h)]
      have hg : G z ≤ 1-v :=
        (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) z hj).trans
          (sub_le_sub_left (hz.trans_ge (inverseTrace_mono _ (le_of_not_ge h))) _)
      linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb.2)]
  have h₂ : (∫ z, (1-D)*A z - A z*N z) ≤ ∫ z, m + (1-inverseTrace f z) - N z := by
    refine integral_mono_ae ((ia.const_mul _).sub iAN)
      (((integrable_const _).add ((integrable_const _).sub iA)).sub iN) ?_
    filter_upwards [inverseD_ae ha,volume.ae_ne (1:I)] with z hz hn
    have he : N z ≤ 1-inverseTrace f z :=
      (upper_inverse hf ha z hi).trans_eq (congrArg (1-·) hz)
    have hq : inverseTrace f z ≤ upperCut f := le_upper_cut (lt_of_le_of_ne z.2.2 hn)
    have hb : A z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hm : inverseTrace f z-D ≤ m := (sub_le_sub hq le_rfl).trans (le_max_left _ _)
    have hm' : 0 ≤ m := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left hm hb.1,mul_le_of_le_one_left hm' hb.2,
      mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr he)]
  erw [integral_sub ((integrable_const v).sub (ib.const_mul v)) iW,
    integral_sub (integrable_const v) (ib.const_mul v),integral_const_mul,
    integral_add (((integrable_const 1).sub ib).sub ig) iBG,
    integral_sub ((integrable_const 1).sub ib) ig,integral_sub (integrable_const 1) ib,
    hW,hB,integral_const,integral_const,probReal_univ,one_smul,one_smul] at h₁
  erw [integral_sub (ia.const_mul (1-D)) iAN,integral_const_mul,hA,
    integral_sub ((integrable_const m).add ((integrable_const 1).sub iA)) iN,
    integral_add (integrable_const m) ((integrable_const 1).sub iA),
    integral_sub (integrable_const 1) iA,integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at h₂
  change 1-(∫ z, G z) ≤ 1*(D+n)-D*n-(∫ z, B z*G z)-(∫ z, A z*N z) at ht
  change v*(1-(ξ:ℝ)-D) ≤ m+(1-∫ z, inverseTrace f z) - ∫ z, N z
  linarith only [ht,h₁,h₂]

#print axioms projection_trial
end Colouring.Continuum
