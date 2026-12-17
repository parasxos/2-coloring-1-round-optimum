module

public import StrictAxesPrice

@[expose] public section


/-! W11. Positive incoming prices dominate the ordered payoff up to the outgoing length. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip ResetData
open Hessian (N D W)
variable {f : Rule} {r i j x y : I}


def envelope (f:Rule) (r i:I) := ∫ x, max (1-(r:ℝ)-N f x i) 0

lemma axis_upper (hf:Measurable f) (r i j:I) :
    pairValue f r (i,j) ≤ envelope f r i + D f i j := by
  have he : (∫ x, bits f (x,i,j)*(inDeg f (x,i):ℝ))=∫ x in inc f i j,N f x i := by
    rw [←integral_indicator (inc_meas hf ..)]
    apply integral_congr_ae
    filter_upwards with x
    change W f x i j * N f x i=_
    by_cases h : x∈inc f i j
    · rw [indicator_of_mem h,Hessian.W_true h,one_mul]
    rw [indicator_of_notMem h,Hessian.W_false h,zero_mul]
  have hu : 0 ≤ ∫ y,bits f (i,j,y)*(outDeg f (j,y):ℝ) :=
    integral_nonneg fun _ => mul_nonneg (bits_bounds _ _).1 (outDeg _ _).2.1
  have h₀ := (integrable_const (1-(r:ℝ))).sub (n_int hf i)
  have h₁ := h₀.sup (integrable_const 0)
  have hh : (∫ x in inc f i j,1-(r:ℝ)-N f x i)≤envelope f r i :=
    (integral_mono h₀.integrableOn h₁.integrableOn fun _ => le_max_left ..).trans
      (setIntegral_le_integral h₁ (Eventually.of_forall fun _ => le_max_right ..))
  rw [integral_sub (integrable_const _) (n_int hf _).integrableOn,setIntegral_const,smul_eq_mul] at hh
  change N f i j*(1-(r:ℝ)) - _ ≤ _ at hh
  change (1-(r:ℝ))*(N f i j+D f i j)-N f i j*D f i j -
    (∫ x, bits f (x,i,j)*(inDeg f (x,i):ℝ))- _ ≤ _
  rw [he]
  have hn : 0≤N f i j := (inDeg f _).2.1
  have hd : 0≤D f i j := (outDeg f _).2.1
  linarith only [hh,hu,mul_nonneg (add_nonneg hn r.2.1) hd]


lemma envelope_limit (hf:Measurable f) (ha:Alternating f) (hj:Stem f r)
    (hm:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    {w:ℕ→I} (hw:∀ n,w n<1) (ht:Tendsto w atTop (𝓝 1)) :
    Tendsto (fun n => envelope f r (w n)) atTop (𝓝 (endpoint f r)) := by
  rw [←null_axis ha hm r,←integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (((integrable_const (1-(r:ℝ))).sub (n_int hf (w n))).sup
      (integrable_const 0)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    exact max_le ((sub_le_self _ (show 0≤N f x (w n) from (inDeg f _).2.1)).trans
      (sub_le_self _ r.2.1)) zero_le_one
  filter_upwards [in_high_limit hf ha,volume.ae_ne (lowerCut f)] with x he hx
  have hh : Tendsto (fun n => max (1-(r:ℝ)-N f x (w n)) 0) atTop
      (𝓝 (max (1-(r:ℝ)-(1-inverseTrace f x)) 0)) :=
    (tendsto_const_nhds.sub (he w hw ht)).max tendsto_const_nhds
  rw [show 1-(r:ℝ)-(1-inverseTrace f x)=inverseTrace f x-r by ring] at hh
  rcases hx.lt_or_gt with h|h
  · rw [indicator_of_notMem (show x∉Ioi (lowerCut f) from not_lt.mpr h.le)]
    rw [show inverseTrace f x = 0 from inverse_zero h,max_eq_right (sub_nonpos.mpr r.2.1)] at hh
    exact hh
  obtain ⟨y,hy,hu⟩ := hj _ h
  have hl : (r:ℝ)≤ inverseTrace f x := (show (r:ℝ)≤y from hy.le).trans (le_inverseTrace ha hu.le)
  rw [indicator_of_mem (show x∈Ioi (lowerCut f) from h)]
  rwa [max_eq_left (sub_nonneg.mpr hl)] at hh

#print axioms axis_upper
#print axioms envelope_limit

end Colouring.Continuum.WeightedLayer
