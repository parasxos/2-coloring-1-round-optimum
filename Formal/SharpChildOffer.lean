module

public import SharpChildCombined
public import TreeWeightedPairData

@[expose] public section


/-! W13. Keep the exterior price of the actual outgoing interval.
Filling only its complement costs at most the low width integral. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Offer
open ZPlateau Strip
open Collapse (n int_in int_out Bounded bbits bn byOut)
variable {f:Rule} {r i y z : I}

lemma incoming (hf:Measurable f) (ha:Alternating f) (hz:z<1)
    (hi:threshold f (z,i)=1) (y:I) :
    (inDeg f (i,y):ℝ)*(1-(z:ℝ)) ≤ ∫ x,bits f (x,i,y)*(inDeg f (x,i):ℝ) := by
  change n f (i,y)*(1-(z:ℝ)) ≤ ∫ x,bits f (x,i,y)*n f (x,i)
  rw [←int_in hf,←integral_mul_const]
  have hw : Bounded (fun x => bits f (x,i,y)) := (bbits hf).comp (by fun_prop)
  have hn : Bounded (fun x => n f (x,i)) := (bn hf).comp (by fun_prop)
  apply integral_mono_ae (hw.int.mul_const _) (hw.mul hn).int
  filter_upwards [volume.ae_ne (1:I)] with x hx
  exact mul_le_mul_of_nonneg_left (inDeg_lower ha hz
    (bit_of_lt ha ((lt_of_le_of_ne (show x≤(1:I) from x.2.2) hx).trans_eq hi.symm)))
    (bits_bounds _ _).1

lemma outgoing (hf:Measurable f) (ha:Alternating f) (hy:y<1)
    (hd : (outDeg f (i,y):ℝ) ≤ 1-t f) :
    (∫ x in Ioi (lowerCut (flipOuter f)),(outDeg f (y,x):ℝ)) -
      (∫ x,bits f (i,y,x)*(outDeg f (y,x):ℝ)) ≤
      (1-t f-(outDeg f (i,y):ℝ))*(1-t f)+total (flipOuter f) := by
  let S := Ioi (lowerCut (flipOuter f))
  let W := fun x => bits f (i,y,x)
  let D := fun x => (outDeg f (y,x):ℝ)
  have hw : Bounded W := (bbits hf).comp (by fun_prop)
  have hu : Bounded D := (byOut hf).comp (show Measurable (fun x => (y,x)) by fun_prop)
  have hs : MeasurableSet S := measurableSet_Ioi
  have hh : ∀ᵐ x:I,x∉S → W x=0 := by
    filter_upwards [volume.ae_ne (lowerCut (flipOuter f))] with x hx he
    have hc : x < lowerCut (flipOuter f) := lt_of_le_of_ne (le_of_not_gt he) hx
    by_cases h : f (i,y,x)=true
    · have hp := outDeg_lower ha (hc.trans_le (lowerCut (flipOuter f)).2.2) h
      exact False.elim (not_lt_of_ge (by linarith only [hp,hd] : t f≤(x:ℝ)) hc)
    simp [W,bits,event,h]
  have he : ∀ᵐ x:I, D x ≤ 1-t f+exc (flipOuter f) x := by
    filter_upwards [inverseD_ae (flipOuter_alt ha)] with x hx
    have hh : D x ≤ 1-inverseTrace (flipOuter f) x :=
      (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) x hy).trans_eq (congrArg (1-·) hx)
    linarith only [hh,show t f≤ inverseTrace (flipOuter f) x+exc (flipOuter f) x from
      lower_exc (flipOuter f) x]
  have h₀ : 1-t f=∫ x, S.indicator (1:I→ℝ) x := (integral_indicator_one hs).trans
    (ResetData.length _) |>.symm
  have h₁ : (outDeg f (i,y):ℝ) = ∫ x,W x := (int_out hf (i,y)).symm
  have h₂ : total (flipOuter f) = ∫ x,S.indicator (exc (flipOuter f)) x := by
    rw [integral_indicator hs]
    exact (exc_total (flipOuter_alt ha)).symm
  have ht := ((Bounded.one.indicator hs).sub hw)
  have hb := (exc_int (flipOuter f)).indicator hs
  change (∫ x in S, D x) - (∫ x, W x*D x) ≤ _
  rw [←integral_indicator hs,← integral_sub (hu.int.indicator hs) (hw.mul hu).int,
    h₂,h₁,h₀,←integral_sub (Bounded.one.indicator hs).int hw.int,←integral_mul_const,
    ←integral_add (ht.int.mul_const _) hb,←h₀]
  apply integral_mono_ae ((hu.int.indicator hs).sub (hw.mul hu).int)
    ((ht.int.mul_const _).add hb)
  filter_upwards [hh,he] with x hx hu'
  by_cases h : x∈S
  · change S.indicator D x - W x*D x ≤ (S.indicator (1:I→ℝ) x-W x)*(1-t f)+S.indicator (exc (flipOuter f)) x
    simp only [indicator_of_mem h,Pi.one_apply]
    have hb : W x ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have hc : 0 ≤ exc (flipOuter f) x := measureReal_nonneg
    linarith only [mul_nonneg hb.1 hc,mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hb.2)]
  simp [h,hx h]

#print axioms incoming
#print axioms outgoing
end Colouring.Continuum.WeightedLayer.Offer
