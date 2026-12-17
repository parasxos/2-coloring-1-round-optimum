module

public import StrictMatchFresh

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData pairValue)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k:Rule} {r x y l : I} {p:Blocks} {π:ℝ}

open ResetData

/-! K08. Keep the outgoing cost term while charging every incoming
vacancy. The rule on the new strips need not be alternating. -/

def debt (h:Rule) (r:I) (p:Pair) :=
  ∫ x in (inc h p.1 p.2)ᶜ, (1-(r:ℝ))-N h x p.1

def cost (h:Rule) (p:Pair) :=
  ∫ y,bits h (p.1,p.2,y)*(outDeg h (p.2,y):ℝ)

lemma debt_paid (hf:Measurable f) {v:Pair}
    (ht:1-(r:ℝ)-(∫ x,(inDeg f (x,v.1):ℝ))+π ≤ pairValue f r v) :
    debt f r v + π + cost f v ≤ (1-N f v.1 v.2-(r:ℝ))*D f v.1 v.2 := by
  have hi := inc_meas hf v.1 v.2
  have hb : (∫ x, bits f (x,v)*(inDeg f (x,v.1):ℝ))=∫ x in inc f v.1 v.2,N f x v.1 := by
    rw [←integral_indicator hi]
    apply integral_congr_ae
    filter_upwards with x
    change W f x v.1 v.2 * N f x v.1=_
    by_cases h : x∈inc f v.1 v.2
    · rw [indicator_of_mem h,W_true h,one_mul]
    rw [indicator_of_notMem h,W_false h,zero_mul]
  unfold pairValue at ht
  rw [hb] at ht
  change _ - (∫ x,N f x v.1) + π ≤ (1-(r:ℝ))*(N f v.1 v.2+D f v.1 v.2)-
    N f v.1 v.2*D f v.1 v.2-_-_ at ht
  unfold cost debt
  rw [integral_sub (integrable_const _) (n_int hf _).integrableOn,setIntegral_const,smul_eq_mul,
    measureReal_compl hi,probReal_univ,show volume.real (inc f v.1 v.2)=N f v.1 v.2 from rfl,
    setIntegral_compl hi (n_int hf _)]
  linarith only [ht]


lemma debt_lower (hf:Measurable f) {τ:ℝ} {p:I×I}
    (u:I) (he:∀ᵐ x:I,τ≤(1-(u:ℝ))-N f x p.1 ∧
      (lowerCut g≤x → N f x p.1≤N f p.1 p.2)) :
    let η:=1-N f p.1 p.2
    let bill:=debt f u p
    η*τ ≤ bill ∧ η*(η-u)-q g*max (η-u-τ) 0 ≤ bill := by
  intro η bill
  let S := (inc f p.1 p.2)ᶜ
  have hm := (inc_meas hf p.1 p.2).compl
  have hm' : volume.real S=η := by
    rw [show S=(inc f p.1 p.2)ᶜ from rfl,measureReal_compl (inc_meas hf ..),probReal_univ]
    rfl
  have hi := ((integrable_const (1-(u:ℝ))).sub (n_int hf p.1)).integrableOn (s:=S)
  have hlo : (∫ _ in S,τ)≤bill :=
    setIntegral_mono_on_ae (integrable_const _) hi hm (he.mono fun _ hx _ => hx.1)
  rw [setIntegral_const,smul_eq_mul,hm'] at hlo
  refine ⟨hlo,?_⟩
  let B:=max (η-u-τ) 0
  let Q:=Iio (lowerCut g)
  have hq : MeasurableSet Q := measurableSet_Iio
  have hb : (∫ x in S,(η-u) - Q.indicator (fun _=> B) x) ≤ bill := by
    refine setIntegral_mono_on_ae ((integrable_const _).sub ((integrable_const _).indicator hq)) hi hm ?_
    filter_upwards [he] with x ⟨hx',h₁⟩ _
    by_cases h:x∈Q
    · rw [indicator_of_mem h]
      linarith only [show η-u-τ≤B from le_max_left ..,hx']
    have hv := h₁ (le_of_not_gt h)
    rw [indicator_of_notMem h,sub_zero]
    unfold η
    linarith only [hv]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hq),
    setIntegral_const,smul_eq_mul,hm',integral_indicator hq,setIntegral_const,smul_eq_mul,
    measureReal_def,Measure.restrict_apply hq,←measureReal_def] at hb
  have hh : volume.real (Q∩S)≤q g := (measureReal_mono inter_subset_left).trans_eq (massIio _)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hh (show 0≤B from le_max_right ..)) _).trans hb


lemma payment_scalar {η q r F Y B A:ℝ} (h:F≤Y) (hq:F≤q-r)
    (hl:η*F≤B) (hu:η*(η-r)-q*max (η-r-F) 0≤B)
    (hb:B+π+A≤(η-r)*Y) :
    A ≤ (q-r)*Y-q*F-π+max (Y-(q-r)) 0^2/4 := by
  rcases le_total η q with hη|hη
  · linarith only [hb,hl,mul_nonneg (sub_nonneg.mpr hη) (sub_nonneg.mpr h),
      sq_nonneg (max (Y-(q-r)) 0)]
  rw [max_eq_left (show 0≤η-r-F by linarith)] at hu
  linarith only [hb,hu,mul_le_mul_of_nonneg_left (le_max_left (Y-(q-r)) 0)
    (sub_nonneg.mpr hη),sq_nonneg ((η-q)-max (Y-(q-r)) 0/2)]

#print axioms debt_lower
#print axioms debt_paid
#print axioms payment_scalar
end Colouring.Continuum.Residual.Arms.Step
