module

public import SharpProjectionOverflow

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

lemma edge_trial (hf : Measurable f) (ha : Alternating f)
    {i j : I} (v : I) {m : I → ℝ} (im : Integrable m volume)
    (hm₀ : ∀ᵐ z, 0 ≤ m z ∧ inverseTrace f z - (outDeg f (i,j):ℝ) ≤ m z) (hi : i < 1) (hj : j < 1)
    (ht : IncomingTest 1 (flipOuter f) (j,i)) :
    let D := (outDeg f (i,j):ℝ)
    (∫ z, min (v:ℝ) (inverseTrace (flipOuter f) z)) - (v:ℝ)*D ≤
      (∫ z, m z) + (1 - ∫ z, inverseTrace f z) - TopAxis.charge f i := by
  let D := (outDeg f (i,j):ℝ)
  let n := (inDeg f (i,j):ℝ)
  let A := fun z => bits f (z,i,j)
  let B := fun z => bits f (i,j,z)
  let N := fun z => (inDeg f (z,i):ℝ)
  let G := fun z => (outDeg f (j,z):ℝ)
  let W := fun z => min (v:ℝ) (inverseTrace (flipOuter f) z)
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
  have iW : Integrable W volume := (integrable_const (v:ℝ)).inf
    (PairStep.price_int (inverseTrace_mono _).measurable (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩))
  have iAN : Integrable (fun z => A z*N z) volume := PairStep.price_int (ma.mul mn) (fun _ =>
    ⟨mul_nonneg (bits_bounds f _).1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg (bits_bounds f _).2).trans measureReal_le_one⟩)
  have iBG : Integrable (fun z => B z*G z) volume := PairStep.price_int (mb.mul mg) (fun _ =>
    ⟨mul_nonneg (bits_bounds f _).1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg (bits_bounds f _).2).trans measureReal_le_one⟩)
  have hA : (∫ z, A z) = n := by
    have hm : MeasurableSet {z | (z,i,j) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (z,i,j) by fun_prop)
    exact integral_indicator_one hm
  have hB : (∫ z, B z) = D := by
    have hm : MeasurableSet {z | (i,j,z) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (i,j,z) by fun_prop)
    exact integral_indicator_one hm
  have h₁ : (∫ z, W z - (v:ℝ)*B z) ≤ ∫ z, 1 - B z - G z + B z*G z := by
    refine integral_mono_ae (iW.sub (ib.const_mul _))
      ((((integrable_const _).sub ib).sub ig).add iBG) ?_
    filter_upwards [inverseD_ae (flipOuter_alt ha)] with z hz
    have hb : B z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hg : G z ≤ 1 - W z :=
      (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) z hj).trans
        (sub_le_sub_left (hz.trans_ge (min_le_right _ _)) _)
    have hw : W z ≤ v := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb.2),
      mul_le_mul_of_nonneg_right hw hb.1]
  have h₂ : (∫ z, (1-D)*A z - A z*N z) ≤ ∫ z, m z + (1-inverseTrace f z) - N z := by
    refine integral_mono_ae ((ia.const_mul _).sub iAN)
      ((im.add ((integrable_const _).sub iA)).sub iN) ?_
    filter_upwards [inverseD_ae ha,hm₀] with z hz hm
    have he : N z ≤ 1-inverseTrace f z :=
      (upper_inverse hf ha z hi).trans_eq (congrArg (1-·) hz)
    have hb : A z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hh : inverseTrace f z-D ≤ m z := hm.2
    linarith only [mul_le_mul_of_nonneg_left hh hb.1,mul_le_of_le_one_left hm.1 hb.2,
      mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr he)]
  erw [integral_sub iW (ib.const_mul (v:ℝ)),integral_const_mul,
    integral_add (((integrable_const 1).sub ib).sub ig) iBG,
    integral_sub ((integrable_const 1).sub ib) ig,integral_sub (integrable_const 1) ib,
    hB,integral_const,probReal_univ,one_smul] at h₁
  erw [integral_sub (ia.const_mul (1-D)) iAN,integral_const_mul,hA,
    integral_sub (im.add ((integrable_const 1).sub iA)) iN,
    integral_add im ((integrable_const 1).sub iA),
    integral_sub (integrable_const 1) iA,integral_const,
    probReal_univ,one_smul] at h₂
  change 1-(∫ z, G z) ≤ 1*(D+n)-D*n-(∫ z, B z*G z)-(∫ z, A z*N z) at ht
  change (∫ z, W z)-(v:ℝ)*D ≤ (∫ z, m z)+(1-∫ z, inverseTrace f z) - ∫ z, N z
  linarith only [ht,h₁,h₂]

#print axioms edge_trial
end Colouring.Continuum
