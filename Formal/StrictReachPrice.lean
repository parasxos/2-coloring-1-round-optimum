module

public import StrictReachAxis

@[expose] public section


/-! W13. The ordered low comparison controls the price of all missing ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
open Hessian (N D W)
open Collapse (Bounded)
variable {f : Rule} {r i j x y : I} {ρ π d : ℝ}


open ResetData
lemma vacancy (hf:Measurable f) (test:LowTest f r π) :
    ∀ᵐ p:I×I,p.1<lowerCut f → lowerCut f<p.2 → 0<D f p.1 p.2 →
      (∫ x in (inc f p.1 p.2)ᶜ, (1-(r:ℝ))-N f x p.1) + π ≤
        (1-N f p.1 p.2-(r:ℝ))*D f p.1 p.2 := by
  filter_upwards [test] with p hp hx hy hd
  have he := hp hx hy hd
  have hi := inc_meas hf p.1 p.2
  have hb : (∫ x, bits f (x,p)*(inDeg f (x,p.1):ℝ))=∫ x in inc f p.1 p.2,N f x p.1 := by
    rw [←integral_indicator hi]
    apply integral_congr_ae
    filter_upwards with x
    change W f x p.1 p.2 * N f x p.1=_
    by_cases h : x∈inc f p.1 p.2
    · rw [indicator_of_mem h,Hessian.W_true h,one_mul]
    rw [indicator_of_notMem h,Hessian.W_false h,zero_mul]
  have hu : 0 ≤ ∫ y,bits f (p.1,p.2,y)*(outDeg f (p.2,y):ℝ) :=
    integral_nonneg fun _ => mul_nonneg (bits_bounds _ _).1 (outDeg _ _).2.1
  unfold pairValue at he
  rw [hb] at he
  change _ - (∫ x,N f x p.1) + π ≤ (1-(r:ℝ))*(N f p.1 p.2+D f p.1 p.2)-
    N f p.1 p.2*D f p.1 p.2-_-_ at he
  rw [integral_sub (integrable_const _) (n_int hf _).integrableOn,setIntegral_const,smul_eq_mul,
    measureReal_compl hi,probReal_univ,show volume.real (inc f p.1 p.2)=N f p.1 p.2 from rfl,
    setIntegral_compl hi (n_int hf _)]
  linarith only [he,hu]

lemma vacant_price (hf:Measurable f) (ha:Alternating f) {τ:ℝ} {p:I×I}
    (hx:p.1<lowerCut f) (hy:lowerCut f<p.2) (u:I) (hu:0≤τ)
    (he:∀ᵐ x:I,τ≤(1-(u:ℝ))-N f x p.1) :
    let η:=1-N f p.1 p.2
    let bill:=∫ x in (inc f p.1 p.2)ᶜ, (1-(u:ℝ))-N f x p.1
    η*τ ≤ bill ∧ η*(η-u)-q f*max (η-u-τ) 0 ≤ bill := by
  intro η bill
  let S := (inc f p.1 p.2)ᶜ
  have hm := (inc_meas hf p.1 p.2).compl
  have hm' : volume.real S=η := by
    rw [show S=(inc f p.1 p.2)ᶜ from rfl,measureReal_compl (inc_meas hf ..),probReal_univ]
    rfl
  have hi := ((integrable_const (1-(u:ℝ))).sub (n_int hf p.1)).integrableOn (s:=S)
  have hlo : (∫ _ in S,τ)≤bill :=
    setIntegral_mono_on_ae (integrable_const _) hi hm (he.mono fun _ hx _ => hx)
  rw [setIntegral_const,smul_eq_mul,hm'] at hlo
  refine ⟨hlo,?_⟩
  let B:=max (η-u-τ) 0
  let Q:=Iio (lowerCut f)
  have hq : MeasurableSet Q := measurableSet_Iio
  have hb : (∫ x in S,(η-u) - Q.indicator (fun _=> B) x) ≤ bill := by
    refine setIntegral_mono_on_ae ((integrable_const _).sub ((integrable_const _).indicator hq)) hi hm ?_
    filter_upwards [he] with x hx' _
    by_cases h:x∈Q
    · rw [indicator_of_mem h]
      linarith only [show η-u-τ≤B from le_max_left ..,hx']
    have hv : N f x p.1≤N f p.1 p.2 :=
      show (inDeg f (x,p.1):ℝ) ≤ inDeg f p from mass_mono fun _ =>
        ha le_rfl (hx.le.trans (le_of_not_gt h)) (hx.trans hy).le
    rw [indicator_of_notMem h,sub_zero]
    unfold η
    linarith only [hv]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hq),
    setIntegral_const,smul_eq_mul,hm',integral_indicator hq,setIntegral_const,smul_eq_mul,
    measureReal_def,Measure.restrict_apply hq,←measureReal_def] at hb
  have hh : volume.real (Q∩S)≤q f := (measureReal_mono inter_subset_left).trans_eq (massIio _)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hh (show 0≤B from le_max_right ..)) _).trans hb

#print axioms vacancy
#print axioms vacant_price


end Colouring.Continuum.WeightedLayer
