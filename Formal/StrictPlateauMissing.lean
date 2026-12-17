module

public import StrictPlateauScore
public import ZeroOverflow

@[expose] public section


/-! Z07. Opposite monotonicity on the central interval controls
both the product of missing areas and the exceptional tail masses. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}
def X (f : Rule) := ∫ i in core f, A f i
def Y (f : Rule) := ∫ i in core f, B f i
def missing (f : Rule) (i : I) := (q f-A f i)*(t f-B f i)

lemma covariance (h : Selected f) : u f*j f ≤ X f*Y f := by
  have anti : Antitone (B f) := fun _ _ he =>
    inverseTrace_mono _ (unitInterval.symm_le_symm.mpr he)
  have e := opposite_means (μ:=volume.restrict (core f)) anti
    (show Monotone (A f) from inverseTrace_mono _)
    (int_unit (mB f) (B_box f)).integrableOn (int_unit (mA f) (A_box f)).integrableOn
    (int_mul (mB f) (mA f) (B_box f) (A_box f)).integrableOn
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,core_length h] at e
  rw [core_j h,mul_comm (X f)]
  simpa only [X,Y,mul_comm (A f _) (B f _)] using e

lemma am_gm (h : Selected f) : 2*scale f*s f ≤ t f*X f+q f*Y f := by
  have hx : 0 ≤ X f := integral_nonneg (fun i => (A_box f i).1)
  have hy : 0 ≤ Y f := integral_nonneg (fun i => (B_box f i).1)
  have pos := add_nonneg (mul_nonneg (tpos h).le hx) (mul_nonneg (qpos h).le hy)
  have eq := congrArg (fun z => scale f*z) (shape h).2.2.2.2.2.2
  have hcov := mul_le_mul_of_nonneg_left (covariance h) (mul_nonneg (qpos h).le (tpos h).le)
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (spos h).le)
    (shape h).2.2.2.2.1) pos).mp
  unfold scale at *
  linarith only [sq_nonneg (t f*X f-q f*Y f),hcov,eq]

lemma missing_int (f : Rule) : Integrable (missing f) volume := by
  have e : missing f = fun i => q f*t f + A f i*B f i - (t f*A f i+q f*B f i) := by
    funext i
    unfold missing
    ring
  rw [e]
  exact ((integrable_const _).add (int_mul (mA f) (mB f) (A_box f) (B_box f))).sub
    (((int_unit (mA f) (A_box f)).const_mul _).add ((int_unit (mB f) (B_box f)).const_mul _))

lemma missing_bound (h : Selected f) : (∫ i in core f, missing f i) ≤ scale f*(1-s f)^2 := by
  have e : missing f = fun i => q f*t f + A f i*B f i - (t f*A f i+q f*B f i) := by
    funext i
    unfold missing
    ring
  have ic : IntegrableOn (fun _ => q f*t f) (core f) volume := (integrable_const _).integrableOn
  have ib := (int_mul (mA f) (mB f) (A_box f) (B_box f)).integrableOn (s:=core f)
  have ix := ((int_unit (mA f) (A_box f)).const_mul (t f)).integrableOn (s:=core f)
  have iy := ((int_unit (mB f) (B_box f)).const_mul (q f)).integrableOn (s:=core f)
  rw [e]
  erw [integral_sub (ic.add ib) (ix.add iy),integral_add ic ib,integral_add ix iy]
  rw [setIntegral_const,smul_eq_mul,core_length h,← core_j h,
    integral_const_mul,integral_const_mul,← X,← Y]
  have z := (shape h).2.2.2.2.2.2
  have a := am_gm h
  unfold scale at *
  linarith only [a,z]

lemma tail_missing (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {i : I} (hi : i ∈ core f) : tailMass f ≤ q f-A f i := by
  let L := {x | x < lowerCut f ∧ edge f < upperTrace f x}
  let R := {x | upperTrace f x ≤ i}
  have sub : L ∪ R ⊆ Iic (lowerCut f) := by
    rintro x (hx|hx)
    · exact hx.1.le
    change x ≤ lowerCut f
    by_contra! h'
    have v : edge f ≤ upperTrace f x := exterior_trace hf ha h h'
    exact hi.2.not_ge (v.trans hx)
  have hd : Disjoint L R := disjoint_left.mpr fun _ l r => hi.2.not_ge (l.2.le.trans r)
  have mr : MeasurableSet R := measurableSet_le (upperTrace_mono ha).measurable measurable_const
  have w := measureReal_mono (μ:=volume) sub
  rw [measureReal_union hd mr,measureReal_def volume (Iic _),unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (lowerCut f).2.1] at w
  exact le_sub_iff_add_le.mpr w

lemma tail_product (h : Selected f) :
    tailMass f * tailMass (flipOuter f) ≤ q f*t f*(1-s f)^2 := by
  have m : (∫ _ in core f, tailMass f * tailMass (flipOuter f)) ≤
      ∫ i in core f, missing f i := by
    refine setIntegral_mono_on (integrable_const _).integrableOn (missing_int _).integrableOn
      measurableSet_Ioo ?_
    intro i hi
    have e := tail_missing h.meas h.alt h.min hi
    have l := tail_missing (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min) (core_flip hi)
    exact mul_le_mul e l measureReal_nonneg (measureReal_nonneg.trans e)
  rw [setIntegral_const,smul_eq_mul,core_length h] at m
  apply le_of_mul_le_mul_left _ (upos h)
  exact (m.trans (missing_bound h)).trans_eq (by unfold scale; ring)

#print axioms missing_bound
#print axioms tail_product
end Colouring.Continuum.ZPlateau
