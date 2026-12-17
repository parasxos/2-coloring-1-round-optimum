module

public import TreeNullTop
public import ZeroMatch

@[expose] public section


/-!
Z06. Integrating a clipped weight gives the deficit from the cap on
one cut. The two ordered comparisons identify these integrals when
the top plateau is null. The smaller cut then bounds both factors.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

namespace NullCap
variable {f : Rule}

def clip (f : Rule) (z : I) := max (wL f z - (lowerCut (flipOuter f):ℝ)) 0

lemma clip_int (hf : Measurable f) (ha : Alternating f) : Integrable (clip f) volume :=
  ((wL_int hf ha).sub (integrable_const _)).sup (integrable_const 0)

lemma clip_val (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f) :
    (∫ z, clip f z) = (∫ z, wL f z) - (lowerCut f:ℝ)*lowerCut (flipOuter f) + overflow f := by
  let t := (lowerCut (flipOuter f):ℝ)
  let g (z : I) := max (t-wL f z) 0
  have ig : Integrable g volume :=
    ((integrable_const t).sub (wL_int hf ha)).sup (integrable_const 0)
  have he : clip f = fun z => wL f z - t + g z := by
    funext z
    change max (wL f z-t) 0 = wL f z-t+max (t-wL f z) 0
    rcases le_total t (wL f z) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  have e : (∫ z, g z) = t*(1-(lowerCut f:ℝ)) + overflow f :=
    BasePair.charge_value hf ha hm
  have hi : Integrable (fun z => wL f z-t) volume := (wL_int hf ha).sub (integrable_const t)
  rw [he,integral_add hi ig,
    integral_sub (wL_int hf ha) (integrable_const t),integral_const,probReal_univ,one_smul,e]
  unfold t
  ring

lemma clip_le (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (hu : 0 ≤ 1 - (lowerCut f:ℝ) - lowerCut (flipOuter f)) :
    (∫ z, clip f z) ≤ (lowerCut f:ℝ) * (1-(lowerCut f:ℝ)-lowerCut (flipOuter f)) := by
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let u := 1-(q:ℝ)-t
  have e : (∫ z, (Iio q).indicator (fun _ => u) z) = (q:ℝ)*u := by
    rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,massIio]
  apply le_trans _ e.le
  refine integral_mono_ae (clip_int hf ha) ((integrable_const u).indicator measurableSet_Iio) ?_
  filter_upwards [volume.ae_ne (0:I),volume.ae_ne q,weight_bounds hf ha hm] with z hz hq hw
  change max (wL f z - (t:ℝ)) 0 ≤ _
  rcases hq.lt_or_gt with he|he
  · rw [indicator_of_mem (show z ∈ Iio q from he)]
    have hl : (q:ℝ) ≤ upperTrace f z :=
      lowerCut_le_upperTrace f (lt_of_le_of_ne z.2.1 hz.symm)
    exact max_le (sub_le_sub (hw.1.trans (sub_le_sub_left hl 1)) le_rfl) hu
  rw [indicator_of_notMem (show z ∉ Iio q from he.not_gt),wL_above ha he]
  exact max_le (sub_nonpos.mpr t.2.1) le_rfl

lemma bottom_clip (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f) :
    j f ≤ (lowerCut (flipOuter f):ℝ)*(∫ z, clip f z) := by
  let t := lowerCut (flipOuter f)
  let v := (Iio t).indicator (1:I → ℝ)
  have iv : Integrable v volume := (integrable_const 1).indicator measurableSet_Iio
  have e : (∫ p : I × I, v p.1*clip f p.2) = (t:ℝ)*(∫ z, clip f z) := by
    rw [Measure.volume_eq_prod,integral_prod_mul v (clip f)]
    unfold v
    rw [integral_indicator_one measurableSet_Iio,massIio]
  unfold j
  rw [bottom_excess hf ha hm]
  apply le_trans _ e.le
  have ip : Integrable (fun p : I × I => v p.1*clip f p.2) volume := iv.mul_prod (clip_int hf ha)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _) ip ?_
  have hmf := flipOuter_minimal hf hm
  filter_upwards [bottom_weight_formula hf ha hm,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (weight_bounds (flipOuter_meas hf) (flipOuter_alt ha) hmf),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (0:I)),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne t)] with p hp hw hz ht
  unfold excessBottom
  rw [← hp,wR_eq]
  rcases ht.lt_or_gt with he|he
  · have hl : (t:ℝ) ≤ upperTrace (flipOuter f) p.1 :=
      lowerCut_le_upperTrace _ (lt_of_le_of_ne p.1.2.1 hz.symm)
    rw [show v p.1 = 1 from indicator_of_mem (show p.1 ∈ Iio t from he) _,one_mul]
    change _ ≤ max (wL f p.2 - (t:ℝ)) 0
    exact max_le_max (by linarith only [hl,hw.1]) le_rfl
  rw [show v p.1 = 0 from indicator_of_notMem (show p.1 ∉ Iio t from he.not_gt) _,
    zero_mul,wL_above (flipOuter_alt ha) he,add_zero]
  exact max_le (sub_nonpos.mpr (wL_box hf ha _).2) le_rfl

end NullCap

open NullCap

theorem Selected.null_cap_of_match {f : Rule} (a : Selected f)
    (h : volume {p | threshold f p = 1} = 0)
    (hm : overflow f = overflow (flipOuter f)) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    j f ≤ t^2*(1-q-t) := by
  intro q t
  have hb := a.null_balance h
  have hf := flipOuter_meas a.meas
  have ha := flipOuter_alt a.alt
  have hm' := flipOuter_minimal a.meas a.min
  have hff : flipOuter (flipOuter f) = f := rfl
  have he : (∫ z, clip f z) = ∫ z, clip (flipOuter f) z := by
    rw [clip_val a.meas a.alt a.min,clip_val hf ha hm',hm,hff,
      area_layer a.meas a.alt,area_layer hf ha]
    linarith only [hb]
  have hu : 0 ≤ 1-t-q := by
    unfold q t
    linarith only [a.localization.2.2.1]
  have hx := clip_le hf ha hm' hu
  have hy := bottom_clip a.meas a.alt a.min
  rw [he] at hy
  rw [hff] at hx
  exact hy.trans ((mul_le_mul_of_nonneg_left hx (lowerCut _).2.1).trans_eq (by unfold q t; ring))
theorem Selected.null_cap {f : Rule} (a : Selected f)
    (h : volume {p | threshold f p = 1} = 0) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    j f ≤ t^2*(1-q-t) :=
  a.null_cap_of_match h a.overflow_control.1

theorem Selected.null_gap {f : Rule} (a : Selected f)
    (h : volume {p | threshold f p = 1} = 0) :
    (lowerCut f:ℝ) - lowerCut (flipOuter f) < 0.015268 := by
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let u := 1-q-t
  have ht : 0 ≤ t := (lowerCut _).2.1
  have hu : 0 ≤ u := by unfold u q t; linarith only [a.localization.2.2.1]
  have hi := a.identity
  rw [(a.null_top h).1,add_zero] at hi
  unfold Sharp.κ₀ at hi
  have hc : j f ≤ t^2*u := a.null_cap h
  have he : 27*j f ≤ (2*t+u)^3 := by
    have hm := mul_nonneg (sq_nonneg (t-u)) (show 0 ≤ 8*t+u by linarith only [ht,hu])
    linarith only [hc,hm]
  change q-t < _
  by_contra! h'
  have hl : 2*t+u ≤ 1-0.015268 := by unfold u; linarith only [h']
  have hu' := pow_le_pow_left₀ (show 0 ≤ 2*t+u by linarith only [ht,hu]) hl 3
  linarith only [hu',he,hi,Tree.tree_upper_bound,Tree.treeValue_bounds.2]

end Colouring.Continuum

#print axioms Colouring.Continuum.Selected.null_cap
#print axioms Colouring.Continuum.Selected.null_gap
