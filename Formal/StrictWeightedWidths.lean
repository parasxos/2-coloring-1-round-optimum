module

public import StrictWeightedCaps
public import StrictWeightedPins

@[expose] public section


/-! W08. The absolute widths coincide with normalized tail lengths after multiplying by the interval length. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

lemma ι_area {S T:Set I} (hq:lowerCut g<σ l) (hs:MeasurableSet S) (hj:S⊆J g l)
    (ht:∀ᵐ z:I,ι g l z∈S ↔ z∈T) :
    volume.real S=Strip.L g l*volume.real T := by
  have hw : ι g l ⁻¹' S=ᵐ[volume] T := ht
  have he := (ι_pres hq).measureReal_preimage hs.nullMeasurableSet
  rw [OneFlat.restrict_mass hs,inter_eq_self_of_subset_left hj,measureReal_def,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0≤Strip.L g l from sub_nonneg.mpr hq.le),←measureReal_def,measureReal_congr hw] at he
  exact he.symm

variable (hq:lowerCut g<σ l) (hf:Measurable g) (ha:Alternating g)
include hq hf ha
lemma post_eq (x:I) :
    volume.real (post g l (ι g l x))=Strip.L g l * tailWidth (residual g l) x := by
  rw [tailWidth,← outBand_zero (residual_alt hq ha)]
  refine ι_area hq (post_meas hf ..) (fun _ hx => hx.1) ?_
  filter_upwards [ι_mem hq] with y hy
  change _ ∧ outMiss g l (ι g l x) (ι g l y)=0 ↔ (outDeg (residual g l) (x,y):ℝ)=0
  erw [and_iff_right hy,←residual_after hq hf (x,y),mul_eq_zero,or_iff_right
    (show 0<Strip.L g l from sub_pos.mpr hq).ne']

lemma pre_eq (x:I) :
    volume.real (pre g l (ι g l x))=Strip.L g l * tailWidth (flipOuter (residual g l)) x := by
  rw [tailWidth,← outBand_zero (flipOuter_alt (residual_alt hq ha))]
  refine ι_area hq (pre_meas hf ..) (fun _ hx => hx.1) ?_
  filter_upwards [ι_mem hq] with y hy
  change _ ∧ inMiss g l (ι g l y) (ι g l x)=0 ↔ (inDeg (residual g l) (y,x):ℝ)=0
  erw [and_iff_right hy,←residual_prior hq hf (y,x),mul_eq_zero,or_iff_right
    (show 0<Strip.L g l from sub_pos.mpr hq).ne']

#print axioms pre_eq
#print axioms post_eq


end Colouring.Continuum.Residual.Arms
