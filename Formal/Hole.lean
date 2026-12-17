module

public import Sharp

@[expose] public section


/-!
S05. A direct positive-hole estimate by a product of the two exterior
masses. No choice of a full line or division by a missing degree.
-/
open MeasureTheory Set
namespace Colouring.Sharp
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma product_int {a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (ha' : ∀ x, a x ∈ Icc (0:ℝ) 1) (hb' : ∀ x, b x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => a x * b x) μ :=
  Integrable.of_bound (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha' x).1 (hb' x).1)]
      exact (mul_le_of_le_one_left (hb' x).1 (ha' x).2).trans (hb' x).2)

private lemma single {a c : X → ℝ} {u v : ℝ} (ha : Integrable a μ) (hc : Integrable c μ)
    (ha' : ∀ x, a x ∈ Icc 0 v) (hc' : ∀ x, c x ∈ Icc u 1) (hu : 0 ≤ u) (hv : v ≤ 1) :
    (∫ x, a x ∂μ) - (∫ x, a x*c x ∂μ) ≤ v*(1-∫ x, c x ∂μ) ∧
    u*(∫ x, a x ∂μ) ≤ ∫ x, a x*c x ∂μ := by
  have hi := product_int ha hc (fun x => ⟨(ha' x).1,(ha' x).2.trans hv⟩)
    (fun x => ⟨hu.trans (hc' x).1,(hc' x).2⟩)
  constructor
  · have h := integral_mono (ha.sub hi) (((integrable_const 1).sub hc).const_mul v)
      (fun x => show a x - a x*c x ≤ v*(1-c x) by
        linarith [mul_le_mul_of_nonneg_right (ha' x).2 (sub_nonneg.mpr (hc' x).2)])
    simpa only [Pi.sub_apply,integral_sub ha hi,integral_const_mul,
      integral_sub (integrable_const 1) hc, integral_const,probReal_univ,one_smul] using h
  · rw [← integral_const_mul]
    exact integral_mono (ha.const_mul _) hi fun x => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hc' x).1 (ha' x).1

private lemma joint {a e : X → ℝ} {B : X → X → ℝ} {t : ℝ}
    (_ht : 0 < t) (ht' : t ≤ 1) (ha : Integrable a μ) (he : Integrable e μ)
    (ha' : ∀ x, a x ∈ Icc 0 t) (he' : ∀ x, e x ∈ Icc 0 t)
    (hB : Measurable (Function.uncurry B)) (hB' : ∀ x y, B x y ∈ Icc (0:ℝ) 1)
    (hb : Integrable (Function.uncurry B) (μ.prod μ))
    (_hd : Integrable (Function.uncurry fun x y => B y x) (μ.prod μ)) :
    t*((∫ y, a y ∂μ) - (∫ y, a y*(∫ x, B x y ∂μ) ∂μ) +
      (∫ x, e x ∂μ) - (∫ x, e x*(∫ y, B x y ∂μ) ∂μ)) ≤
      t^2*(1-∫ x, ∫ y, B x y ∂μ ∂μ) + (∫ y, a y ∂μ)*(∫ x, e x ∂μ) := by
  have hi (x) : Integrable (B x) μ :=
    Integrable.of_bound (hB.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        change ‖B x y‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (hB' x y).1]; exact (hB' x y).2)
  have hbox (x) : (∫ y, B x y ∂μ) ∈ Icc (0:ℝ) 1 :=
    ⟨integral_nonneg (fun y => (hB' x y).1), by
      simpa using integral_mono (hi x) (integrable_const 1) (fun y => (hB' x y).2)⟩
  have hab : Integrable (Function.uncurry (fun x y => a y*B x y)) (μ.prod μ) := by
    have h : Integrable (fun p : X × X => a p.2) (μ.prod μ) := ha.comp_snd μ
    exact product_int h hb (fun p => ⟨(ha' p.2).1,(ha' p.2).2.trans ht'⟩)
      (fun p => hB' p.1 p.2)
  have h1 (x y) : t*(a y - a y*B x y + e x - e x*B x y) ≤
      t^2*(1-B x y)+a y*e x := by
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha' y).2)
      (sub_nonneg.mpr (he' x).2)) (sub_nonneg.mpr (hB' x y).2),
      mul_nonneg (mul_nonneg (ha' y).1 (he' x).1) (hB' x y).1]
  have h2 (x) : t*((∫ y, a y ∂μ) - (∫ y, a y*B x y ∂μ) + e x - e x*(∫ y, B x y ∂μ)) ≤
      t^2*(1-∫ y, B x y ∂μ) + (∫ y, a y ∂μ)*e x := by
    have hi' := product_int ha (hi x) (fun y => ⟨(ha' y).1,(ha' y).2.trans ht'⟩) (hB' x)
    have h := integral_mono ((((ha.sub hi').add (integrable_const (e x))).sub
      ((hi x).const_mul (e x))).const_mul t)
      ((((integrable_const 1).sub (hi x)).const_mul (t^2)).add (ha.mul_const (e x))) (h1 x)
    erw [integral_const_mul,
      integral_sub ((ha.sub hi').add (integrable_const (e x))) ((hi x).const_mul (e x)),
      integral_add (ha.sub hi') (integrable_const (e x)), integral_sub ha hi',
      integral_add (((integrable_const 1).sub (hi x)).const_mul (t^2)) (ha.mul_const (e x)),
      integral_const_mul (t^2),integral_sub (integrable_const 1) (hi x)] at h
    simpa only [integral_const_mul,integral_mul_const,integral_const,probReal_univ,one_smul] using h
  have hc : Integrable (fun x => ∫ y, B x y ∂μ) μ := hb.integral_prod_left
  have hi' := product_int he hc (fun x => ⟨(he' x).1,(he' x).2.trans ht'⟩) hbox
  have hj : Integrable (fun x => ∫ y, a y*B x y ∂μ) μ := hab.integral_prod_left
  let A := ∫ y, a y ∂μ
  have h := integral_mono (((((integrable_const A).sub hj).add he).sub hi').const_mul t)
    ((((integrable_const 1).sub hc).const_mul (t^2)).add (he.const_mul A)) h2
  erw [integral_const_mul,
    integral_sub (((integrable_const A).sub hj).add he) hi',
    integral_add ((integrable_const A).sub hj) he, integral_sub (integrable_const A) hj,
    integral_add (((integrable_const 1).sub hc).const_mul (t^2)) (he.const_mul A),
    integral_const_mul (t^2),integral_sub (integrable_const 1) hc] at h
  erw [integral_integral_swap hab] at h
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul] using h

private lemma hole_algebra {A C b D E u v t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ha : A-D ≤ v*b ∧ u*A ≤ D) (hc : C-E ≤ u*b ∧ v*C ≤ E)
    (hjoint : u < t → v < t → t*(A-D+C-E) ≤ t^2*b+A*C)
    (h : D+E < t*(A+C-b)) : 4*(1-t)^3 < t*b := by
  have hD := (mul_nonneg hu hA).trans ha.2
  have hE := (mul_nonneg hv hC).trans hc.2
  have hut : u < t := by
    by_contra! h'
    linarith [ha.2,mul_le_mul_of_nonneg_right h' hA,
      mul_le_mul_of_nonneg_left (hc.1.trans (mul_le_of_le_one_left hb hu')) ht.le,
      mul_le_of_le_one_left hE ht'.le]
  have hvt : v < t := by
    by_contra! h'
    linarith [hc.2,mul_le_mul_of_nonneg_right h' hC,
      mul_le_mul_of_nonneg_left (ha.1.trans (mul_le_of_le_one_left hb hv')) ht.le,
      mul_le_of_le_one_left hD ht'.le]
  have hh : (1-t)*(A+C) < t*b := by
    linarith only [ha.1,hc.1,h,mul_le_mul_of_nonneg_right hut.le hb,
      mul_le_mul_of_nonneg_right hvt.le hb]
  have hp := sub_pos.mpr ht'
  have h0 := lt_of_le_of_lt (mul_nonneg hp.le (add_nonneg hA hC)) hh
  have hj : (1-t)*(t*b) < A*C := by
    have hm : b < A-D+C-E := by nlinarith [mul_le_of_le_one_left (add_nonneg hD hE) ht'.le]
    linarith only [hjoint hut hvt,mul_lt_mul_of_pos_left hm ht]
  apply lt_of_mul_lt_mul_right _ h0.le
  linarith only [mul_lt_mul_of_pos_left hj (show 0 < 4*(1-t)^2 by positivity),
    mul_nonneg (sq_nonneg (1-t)) (sq_nonneg (A-C)),
    pow_le_pow_left₀ (mul_nonneg hp.le (add_nonneg hA hC)) hh.le 2]

theorem degree_hole {A B C : X → X → ℝ} {U V : X → ℝ}
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hC : Measurable (Function.uncurry C)) (hU : Measurable U) (hV : Measurable V)
    (hA' : ∀ x y, A x y ∈ Set.Icc (0:ℝ) 1) (hB' : ∀ x y, B x y ∈ Set.Icc (0:ℝ) 1)
    (hC' : ∀ x y, C x y ∈ Set.Icc (0:ℝ) 1) (hU' : ∀ x, U x ∈ Set.Icc (0:ℝ) 1)
    (hV' : ∀ x, V x ∈ Set.Icc (0:ℝ) 1)
    (hAV : ∀ x y, A x y ≤ V y) (hCU : ∀ x y, C x y ≤ U y)
    (hUB : ∀ x y, U y ≤ B y x) (hVB : ∀ x y, V y ≤ B x y)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : ((∫ x, (∫ y, A x y ∂μ)*(∫ z, B z x ∂μ) ∂μ) +
        ∫ x, (∫ y, C x y ∂μ)*(∫ z, B x z ∂μ) ∂μ) <
      t*((∫ x, ∫ y, A x y ∂μ ∂μ)+(∫ x, ∫ y, C x y ∂μ ∂μ)-
        (1-∫ x, ∫ y, B x y ∂μ ∂μ))) :
    4*(1-t)^3 < t*(1-∫ x, ∫ y, B x y ∂μ ∂μ) := by
  have hD : Measurable (Function.uncurry (fun x y => B y x)) := hB.comp measurable_swap
  have ha := (pair_integrable (μ := μ) hA hA').integral_prod_left
  have hc := (pair_integrable (μ := μ) hC hC').integral_prod_left
  have hb := pair_integrable (μ := μ) hB hB'
  have hd := (pair_integrable (μ := μ) hD (fun x y => hB' y x)).integral_prod_left
  have hu : 0 ≤ ∫ x, U x ∂μ := integral_nonneg (fun x => (hU' x).1)
  have hv : 0 ≤ ∫ x, V x ∂μ := integral_nonneg (fun x => (hV' x).1)
  have h1 := row_box (μ := μ) hA hV hA' hV' hAV
  have h2 := row_box (μ := μ) hC hU hC' hU' hCU
  have h3 := col_box (μ := μ) hD hU (fun x y => hB' y x) hU' hUB
  have h4 := col_box (μ := μ) hB hV hB' hV' hVB
  have h5 := mean_box hd h3
  have h6 := mean_box hb.integral_prod_left h4
  have hs := single ha hd h1 h3 hu (h6.1.trans h6.2)
  erw [(integral_integral_swap hb).symm] at hs
  refine hole_algebra ht ht' hu hv (h5.1.trans h5.2) (h6.1.trans h6.2)
    (mean_box ha h1).1 (mean_box hc h2).1 (sub_nonneg.mpr h6.2)
    hs (single hc hb.integral_prod_left h2 h4 hv (h5.1.trans h5.2)) ?_ h
  intro hut hvt
  exact joint ht ht'.le ha hc (fun x => ⟨(h1 x).1,(h1 x).2.trans hvt.le⟩)
    (fun x => ⟨(h2 x).1,(h2 x).2.trans hut.le⟩) hB hB' hb
    (pair_integrable hD (fun x y => hB' y x))

end
end Colouring.Sharp
#print axioms Colouring.Sharp.degree_hole
