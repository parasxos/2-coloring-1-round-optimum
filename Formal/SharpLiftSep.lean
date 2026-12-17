module

public import SharpLiftOuter

@[expose] public section


/-! W12. Separate the two exterior ranks with the exact hinge formula. -/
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

def sepTop (f:Rule) (r x:I) := ∫ z,max (1-(r:ℝ)-N f x z) 0

lemma State.sep_bounds :
    ∀ᵐ p:Pair,sepTop f r p.1-middle f p.2≤ separated f r p ∧ separated f r p≤ sepTop f r p.1 := by
  filter_upwards [center_fiber d.sign] with p hs
  have hn : Integrable (fun z=>N f p.1 z) volume :=
    ((Hessian.N_bd d.meas).comp (measurable_const.prodMk measurable_id)).int
  have hd : Integrable (fun z=>D f z p.2) volume :=
    ((Hessian.D_bd d.meas).comp (measurable_id.prodMk measurable_const)).int
  have hi : Integrable (fun z=>max (1-(r:ℝ)-N f p.1 z-D f z p.2) 0) volume :=
    (((integrable_const _).sub hn).sub hd).sup (integrable_const _)
  have he : Integrable (fun z=>max (1-(r:ℝ)-N f p.1 z) 0) volume :=
    ((integrable_const _).sub hn).sup (integrable_const _)
  have h : separated f r p=(∫ z,max (1-(r:ℝ)-N f p.1 z-D f z p.2) 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hs] with z hz
    by_cases hw:f (p.1,z,p.2)=true
    · have h₀:N f p.1 z+D f z p.2≤1-(r:ℝ) := hz.mp hw
      rw [W_true hw,one_mul,max_eq_left (by linarith only [h₀])]
    have h₀ : 1-(r:ℝ)<N f p.1 z+D f z p.2 := lt_of_not_ge (mt hz.mpr hw)
    rw [W_false hw,zero_mul,max_eq_right (by linarith only [h₀])]
  rw [h,sepTop,middle,←integral_sub he hd]
  refine ⟨integral_mono (he.sub hd) hi ?_,integral_mono hi he ?_⟩
  · intro z
    rw [sub_le_iff_le_add]
    have h₀:0≤D f z p.2 := (outDeg f _).2.1
    exact max_le (sub_le_iff_le_add.mp (le_max_left ..)) (add_nonneg (le_max_right ..) h₀)
  intro z
  exact max_le_max (sub_le_self _ (outDeg f (z,p.2)).2.1) le_rfl

lemma State.sep_min (x:I) : 1-(r:ℝ)-middle f x≤ sepTop f r x := by
  have hn : Integrable (fun z=>N f x z) volume :=
    ((Hessian.N_bd d.meas).comp (measurable_const.prodMk measurable_id)).int
  have he : Integrable (fun z=>1-(r:ℝ)-N f x z) volume := (integrable_const _).sub hn
  have h:=(integral_mono he (he.sup (integrable_const 0)) (fun _=>le_max_left ..))
  rw [integral_sub (integrable_const _) hn,integral_const,probReal_univ,one_smul,middle_eq d.meas] at h
  exact h

lemma State.sep_exact : ∀ᵐ x:I,x<lowerCut f →
    sepTop f r x=1-(r:ℝ)-middle f x+(r:ℝ)*(1-q f-WeightedLayer.rise f x) := by
  filter_upwards [ae_fwd d.high_price,d.row_value] with x hp hx hy
  let S: Set I:={z | (x,z)∈selected f}
  have hs : MeasurableSet S := (WeightedLayer.selected_meas d.meas).preimage
    (measurable_const.prodMk measurable_id)
  have hi : Integrable (S.indicator (1:I→ℝ)) volume := (integrable_const _).indicator hs
  have hn : Integrable (fun z=>N f x z) volume :=
    ((Hessian.N_bd d.meas).comp (measurable_const.prodMk measurable_id)).int
  rw [←hx hy,Action.row,←integral_indicator_one hs,←integral_const_mul,
    ←middle_eq d.meas,←show (∫ _:I,1-(r:ℝ))=1-(r:ℝ) by rw [integral_const,probReal_univ,one_smul],
    ←integral_sub (integrable_const _) hn]
  have he : Integrable (fun z=>1-(r:ℝ)-N f x z) volume := (integrable_const _).sub hn
  rw [←integral_add he (hi.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hp] with z hz
  by_cases hw:z∈S
  · rw [indicator_of_mem hw,show N f x z=1 from hw,Pi.one_apply,max_eq_right
      (by linarith only [show 0<(r:ℝ) from d.pos])]
    ring
  rw [indicator_of_notMem hw,mul_zero,add_zero,max_eq_left (sub_nonneg.mpr (hz hy (fun h=>hw h)))]

#print axioms State.sep_exact
end Colouring.Continuum.Residual.Arms.Lift
