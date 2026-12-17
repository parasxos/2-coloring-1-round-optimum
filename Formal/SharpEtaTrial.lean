module

public import SharpEtaBase

@[expose] public section


/-! The all-incoming trial. On high centers monotonicity improves
the margin on every omitted label. The free increment R avoids
choosing representatives of the threshold of the omitted interval. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ}

private theorem unit_int {g : I → ℝ} (hm : Measurable g)
    (hg : ∀ z, g z ∈ Icc (0:ℝ) 1) : Integrable g volume := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hg z).1]
  exact (hg z).2

theorem incoming_floor (hf : Measurable f) (ha : Alternating f)
    {i w q : I} (hi : i < q) (hw : q < w)
    (ho : IncomingTest τ f (i,w)) {L R : ℝ}
    (hl : ∀ z : I, 0 < z → L ≤ τ-Tree.incoming (event f) (z,i))
    (hr : 0 ≤ R) (hr' : R = 0 ∨ L+R ≤ τ-Tree.incoming (event f) (i,w)) :
    let n := Tree.incoming (event f) (i,w)
    let Y := Tree.outgoing (event f) (i,w)
    (L+R)*(1-n)-(q:ℝ)*R ≤ (τ-n)*Y := by
  let a := fun z : I => bits f (z,i,w)
  let N := fun z : I => Tree.incoming (event f) (z,i)
  have hm : Measurable a := (bits_meas hf).comp (show Measurable (fun z : I => (z,i,w)) by fun_prop)
  have hm' : Measurable N := (incoming_meas (event_meas hf)).comp (measurable_id.prodMk measurable_const)
  have ia : Integrable a volume := unit_int hm fun _ => bits_bounds _ _
  have iN : Integrable N volume := unit_int hm' fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  have ian : Integrable (fun z => a z*N z) volume := by
    refine unit_int (hm.mul hm') fun z => ?_
    have hb : a z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    exact ⟨mul_nonneg hb.1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg hb.2).trans measureReal_le_one⟩
  have he : (∫ z, a z) = Tree.incoming (event f) (i,w) := by
    have hh : MeasurableSet {z : I | (z,i,w) ∈ event f} :=
      (event_meas hf).preimage (show Measurable (fun z : I => (z,i,w)) by fun_prop)
    exact integral_indicator_one hh
  have hp : 0 ≤ ∫ y, bits f (i,w,y)*Tree.outgoing (event f) (w,y) :=
    integral_nonneg fun _ => mul_nonneg (bits_bounds f _).1 measureReal_nonneg
  have hN (z : I) (hz : q ≤ z) : N z ≤ Tree.incoming (event f) (i,w) :=
    measureReal_mono (μ := volume) (show {x | (x,z,i) ∈ event f} ⊆ {x | (x,i,w) ∈ event f}
      from fun _ h => Bool.le_iff_imp.mp (ha le_rfl (hi.le.trans hz) (hi.trans hw).le) h)
  let W := (Iio q).indicator (fun _ => R)
  have iW : Integrable W volume := (integrable_const R).indicator measurableSet_Iio
  have hW : (∫ z, W z) = (q:ℝ)*R := by
    unfold W; rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,
      measureReal_def,unitInterval.volume_Iio,ENNReal.toReal_ofReal q.2.1]
  have h₁ : (∫ z, (L+R) - (L+R)*a z - W z) ≤
      ∫ z, τ - τ*a z - N z + a z*N z := by
    refine integral_mono_ae (((integrable_const _).sub (ia.const_mul _)).sub iW)
      ((((integrable_const _).sub (ia.const_mul _)).sub iN).add ian) ?_
    filter_upwards [volume.ae_ne (0:I)] with z hz
    have hz' : (0:I) < z := lt_of_le_of_ne (show (0:I) ≤ z from z.2.1) hz.symm
    have hb : a z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hl' : L ≤ τ-N z := hl z hz'
    unfold W
    by_cases h : z < q
    · rw [indicator_of_mem (show z ∈ Iio q from h)]
      linarith only [mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr hb.2),mul_nonneg hr hb.1]
    · rw [indicator_of_notMem (show z ∉ Iio q from h)]
      have hh : L+R ≤ τ-N z := by
        rcases hr' with rfl|e
        · rwa [add_zero]
        · exact e.trans (sub_le_sub_left (hN z (le_of_not_gt h)) _)
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hb.2)]
  erw [integral_sub ((integrable_const (L+R)).sub (ia.const_mul (L+R))) iW,
    integral_sub (integrable_const (L+R)) (ia.const_mul (L+R)),integral_const_mul,
    integral_add (((integrable_const τ).sub (ia.const_mul τ)).sub iN) ian,
    integral_sub ((integrable_const τ).sub (ia.const_mul τ)) iN,
    integral_sub (integrable_const τ) (ia.const_mul τ),integral_const_mul,
    hW,he,integral_const,integral_const,probReal_univ,one_smul,one_smul] at h₁
  unfold IncomingTest at ho
  dsimp only [a,N] at ho h₁ ⊢
  linarith only [h₁,hp,ho]

#print axioms incoming_floor
end Colouring.Continuum
