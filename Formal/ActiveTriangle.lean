module

public import StrictSaturation
public import ActivePair
public import StrictChildHigh

@[expose] public section


/-! E06. The support at a right endpoint gives an exact lower triangle
for the price paid by a pair. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
open Collapse (n Y bn byOut bbits Bounded)
variable {f : Rule} {r : I}

def tri (r : I) := {p : I × I | σ r < p.1 ∧ p.1 ≤ p.2}
lemma tri_meas (r : I) : MeasurableSet (tri r) :=
  ((measurableSet_Ioi (a:=σ r)).preimage measurable_fst).inter
    (measurableSet_le (f:=fun p : I × I => p.1) (g:=fun p => p.2) measurable_fst measurable_snd)
def missing (f : Rule) (r z : I) := ∫ p in tri r, 1-bits f (z,p)

lemma missing_nonneg (f : Rule) (r z : I) : 0 ≤ missing f r z :=
  integral_nonneg (fun _ => sub_nonneg.mpr (bits_bounds f _).2)

lemma missing_int (hf : Measurable f) (r : I) : Integrable (missing f r) volume := by
  let S := (Prod.snd : T → I × I) ⁻¹' tri r
  have hm : MeasurableSet S := (tri_meas r).preimage measurable_snd
  have he (z : I) : missing f r z = ∫ p : I × I, S.indicator (fun x => 1-bits f x) (z,p) := by
    rw [missing,← integral_indicator (tri_meas r)]
    rfl
  rw [funext he]
  exact (((Bounded.const 1).sub (bbits hf)).int.indicator hm).integral_prod_left

lemma tri_expand {g : I × I → ℝ} (hi : Integrable g volume) (r : I) :
    (∫ p in tri r, g p) = ∫ y in Ioc (σ r) 1, ∫ a in Ioc (σ r) y, g (a,y) := by
  rw [← integral_indicator (tri_meas r),Measure.volume_eq_prod,
    integral_prod_symm _ (hi.indicator (tri_meas r)),← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : σ r < y
  · rw [indicator_of_mem (show y ∈ Ioc (σ r) 1 from ⟨h,y.2.2⟩),
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [indicator_of_notMem (show y ∉ Ioc (σ r) 1 from fun he => h he.1)]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun a =>
    indicator_of_notMem (show (a,y) ∉ tri r from fun e => h (e.1.trans_le e.2)) _)

lemma tri_size (r : I) : volume.real (tri r) = (r:ℝ)^2/2 := by
  have h : (∫ z in Ioc (σ r) 1, (z:ℝ)) = 1/2 - (σ r:ℝ)^2/2 := by
    have hi : Integrable (fun z : I => (z:ℝ)) volume :=
      PairStep.price_int measurable_subtype_coe (fun z => z.2)
    have hs := split_low hi (show σ r ≤ 1 from (σ r).2.2)
    rw [Child.first_moment,Child.first_moment,show ((1:I):ℝ) = 1 from rfl] at hs
    linarith
  have he : volume.real (tri r) = ∫ y in Ioc (σ r) 1, (y:ℝ)-(σ r:ℝ) := by
    rw [← integral_indicator_one (tri_meas r),integral_indicator (tri_meas r),
      tri_expand (g := (1:I × I → ℝ)) (integrable_const (1:ℝ)) r]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only [Pi.one_apply]
    rw [setIntegral_const,smul_eq_mul,len hy.1.le,mul_one]
  rw [he,integral_sub (PairStep.price_int measurable_subtype_coe
    (fun z => z.2)).integrableOn (integrable_const _),h,setIntegral_const,smul_eq_mul,
    len (show σ r ≤ 1 from (σ r).2.2),show ((1:I):ℝ) = 1 from rfl,
    show (σ r:ℝ) = 1-(r:ℝ) from rfl]
  ring

lemma price_triangle (hf : Measurable f) (ha : Alternating f) (p : I × I) (r : I) :
    (min (Y f p) (r:ℝ))^2/2 - missing f r p.2 ≤
      ∫ a, bits f (p.1,p.2,a)*Y f (p.2,a) := by
  let v := min (outDeg f p) r
  have hv : (v:ℝ) = min (Y f p) (r:ℝ) := rfl
  have hs : tri v ⊆ tri r := fun _ h =>
    ⟨(unitInterval.symm_le_symm.mpr (min_le_right _ _)).trans_lt h.1,h.2⟩
  let G (z : I × I) := bits f (p.1,p.2,z.1) * bits f (p.2,z)
  have hg : Bounded G := ((bbits hf).comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_fst))).mul
      ((bbits hf).comp (measurable_const.prodMk measurable_id))
  have hi := ((bbits hf).comp ((measurable_const (a:=p.2)).prodMk
    (measurable_id (α:=I × I)))).int
  have hm : (∫ z in tri v, 1-bits f (p.2,z)) ≤ missing f r p.2 :=
    setIntegral_mono_set ((integrable_const _).sub hi).integrableOn
      (Eventually.of_forall fun z => sub_nonneg.mpr (bits_bounds f _).2) (Eventually.of_forall hs)
  have hc : volume.real (tri v) - (∫ z in tri v, 1-bits f (p.2,z)) = ∫ z in tri v, G z := by
    erw [integral_sub (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,
      mul_one,sub_sub_cancel]
    apply setIntegral_congr_fun (tri_meas v)
    intro z hz
    have he : f (p.1,p.2,z.1) = true := by
      by_contra hn
      have hh : Y f p ≤ 1-(z.1:ℝ) :=
        value_upper (flipOuter_alt ha) (i:=p.2) (x:=p.1) (z:=z.1) hn
      have hx : 1-(v:ℝ) < z.1 := hz.1
      linarith only [hx,hh,show (v:ℝ) ≤ Y f p from min_le_left _ _]
    unfold G
    rw [show bits f (p.1,p.2,z.1) = 1 from indicator_of_mem
      (show (p.1,p.2,z.1) ∈ event f from he) _,one_mul]
    rfl
  have hl := setIntegral_le_integral (s:=tri v) hg.int
    (Eventually.of_forall fun _ => mul_nonneg (bits_bounds f _).1 (bits_bounds f _).1)
  have hu : (∫ z, G z) = ∫ a, bits f (p.1,p.2,a)*Y f (p.2,a) := by
    rw [Measure.volume_eq_prod,integral_prod _ hg.int]
    apply integral_congr_ae
    filter_upwards with a
    dsimp only [G]
    rw [integral_const_mul]
    exact congrArg (bits f (p.1,p.2,a) * ·) (Collapse.int_out hf (p.2,a))
  rw [tri_size,hv] at hc
  exact (sub_le_sub_left hm _).trans (hc.le.trans (hl.trans hu.le))

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.price_triangle
