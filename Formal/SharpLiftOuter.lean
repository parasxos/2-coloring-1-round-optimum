module

public import StrictLiftPrices

@[expose] public section


/-! W12. Both outer placements can be controlled by their one-rank errors. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip
open Hessian (N D W W_false W_true)
open WeightedLayer (selected Pinned pairValue rise HighTest)
open Collapse (Bounded)
variable {f:Rule} {r x y : I} (d:State f r)
include d

lemma State.outer_cost :
    ∀ᵐ p:Pair,p.2<1 →
    face (flipOuter f) p.1-full f-tolerance f p.2≤Hessian.outer f p.1 p.2 ∧
    Hessian.outer f p.1 p.2≤face (flipOuter f) p.1-full f := by
  have hh:=pair_bits d.meas
  rw [Measure.volume_eq_prod (α:=I) (β:=Pair)] at hh
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hh)] with p hp hy
  let a:=fun z:Pair=>W f p.1 z.1 z.2
  let b:=fun z:Pair=>W f z.1 z.2 p.2
  have ha : Bounded a := (Collapse.bbits d.meas).comp (measurable_const.prodMk measurable_id)
  have hb : Bounded b := (Collapse.bbits d.meas).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hi : Integrable (fun z=>a z*b z) volume := (ha.mul hb).int
  constructor
  · have h : (∫ z, a z+b z-1)≤∫ z,a z*b z := by
      refine integral_mono ((ha.int.add hb.int).sub (integrable_const _)) hi ?_
      intro z
      have ha' : a z≤1 := (bits_bounds f _).2
      have hb' : b z≤1 := (bits_bounds f _).2
      linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
    erw [integral_sub (ha.int.add hb.int) (integrable_const _),integral_add ha.int hb.int,
      integral_const,probReal_univ,one_smul,show (∫ z,a z)=_ from face_other d.meas p.1,
      show (∫ z,b z)=_ from face_integral d.meas p.2] at h
    unfold tolerance
    change _≤∫ z,a z*b z
    linarith only [h]
  have hi₀:=integrable_indicator_iff (WeightedLayer.selected_meas d.meas) |>.mpr
    (show IntegrableOn (1:Pair→ℝ) (selected f) volume from (integrable_const _).integrableOn)
  have h : (∫ z,a z*b z)≤∫ z,a z-(selected f).indicator (1:Pair→ℝ) z := by
    refine integral_mono_ae hi (ha.int.sub hi₀) ?_
    filter_upwards [d.none_left,hp] with z hz ht
    by_cases h : z∈selected f
    · have h₁ : a z=1 := W_true (ht.1 h)
      have h₂ : b z=0 := W_false fun hh=>out_positive_of_bit d.alt hy hh (hz h)
      rw [h₁,h₂,indicator_of_mem h];simp
    rw [indicator_of_notMem h,sub_zero]
    exact mul_le_of_le_one_right (bits_bounds f _).1 (bits_bounds f _).2
  rw [integral_sub ha.int hi₀,integral_indicator_one (WeightedLayer.selected_meas d.meas),
    show (∫ z,a z)=_ from face_other d.meas p.1] at h
  exact h

lemma State.high_price :
    ∀ᵐ p:Pair,p.1<lowerCut f → N f p.1 p.2≠1 → N f p.1 p.2≤1-(r:ℝ) := by
  filter_upwards [d.sign.top_inverse d.meas d.alt,d.sign.out_positive_le] with p hi ho hx hn
  refine ho (fun he=>hn ?_)
  exact (hi he).trans (by rw [show inverseTrace f p.1=0 from inverse_zero hx,sub_zero])

lemma State.full_price :
    ∀ᵐ p:Pair,p.2<1 → N f p.1 p.2=1 → pairValue f r p=1-(r:ℝ)-face f p.1 := by
  filter_upwards [d.none_left,ae_before (pair_bits d.meas)] with p hn hb _ h
  have h₁ : (∫ x,bits f (x,p)*(inDeg f (x,p.1):ℝ))=face f p.1 := by
    apply integral_congr_ae
    filter_upwards [hb] with x hx
    rw [show bits f (x,p)=1 from W_true (hx.1 h),one_mul]
    rfl
  have h₂ : (∫ y,bits f (p.1,p.2,y)*(outDeg f (p.2,y):ℝ))=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (1:I)] with y hy
    rw [show bits f (p.1,p.2,y)=0 from W_false fun hh=>
      out_positive_of_bit d.alt (lt_of_le_of_ne y.2.2 hy) hh (hn h),zero_mul]
    rfl
  rw [pairValue,h₁,h₂,show (inDeg f p:ℝ)=1 from h,show (outDeg f p:ℝ)=0 from hn h]
  ring

#print axioms State.outer_cost
#print axioms State.full_price
end Colouring.Continuum.Residual.Arms.Lift
