module

public import SharpStripCutoff

@[expose] public section


/-! A07. Both the vertical weight and the amount missing from a row
are nondecreasing. Their covariance is enough, without choosing an
average on a variable subinterval. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

abbrev highM (g : Rule) (l : I) := ∫ x in High g l, M g l x

variable (a : Endpoint f g e X s m) (b : Prefix f g h l p)
include a b

lemma shell_area (hl : (l:ℝ) < t g) : area (flipOuter f)/(t g-l) ≤ vm f := by
  apply (div_le_iff₀ (sub_pos.mpr hl)).mpr
  rw [a.t_eq,mul_comm (vm f),suffix_area a b.flat]
  have hx : l ≤ lowerCut (flipOuter f) := b.flat.trans a.firstLow_flat.leR
  have hh : (∫ x in Ioo l (lowerCut (flipOuter f)), V f x) ≤
      ∫ _ in Ioo l (lowerCut (flipOuter f)), vm f :=
    setIntegral_mono_on (V_bd a.common.alt).int.integrableOn (integrable_const _) measurableSet_Ioo
      (fun _ hx => V_upper f hx.2)
  rw [setIntegral_const,smul_eq_mul,massIoo hx] at hh
  exact hh

lemma loss_lower (hl : (l:ℝ)<t g) :
    (u g-(q g-t g))*dM g l + (q g-t g-area (flipOuter f)/(t g-l))*highM g l ≤ OLoss g l := by
  have hg := a.flat.meas
  have hh := a.flat.alt
  have hM := M_bd hg l
  have hZ := Z_bd g
  have he : OLoss g l = (u g-(q g-t g))*dM g l +
      ∫ y in High g l, Z g y*M g l y := by
    have hc : (∫ y in Low g, Z g y*M g l y)=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with y hy
      rw [Z_zero _ hy.2.le,zero_mul];rfl
    have hs := split_interval (hZ.mul hM).int (left_core a.term.sel).le (right_core a b)
    rw [hc,zero_add] at hs
    change (∫ _ in J g l, _) = _ + ∫ y in High g l, _ 
    rw [← hs]
    change _ = _*(∫ y in J g l, M g l y)+_
    rw [← integral_const_mul,← integral_add (hM.int.const_mul _).integrableOn (hZ.mul hM).int.integrableOn]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    have hi : Bounded (fun z => centralTrace g l (y,z)) :=
      (central_bd hg l).comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [integral_mul_const,integral_sub (integrable_const 1) hi.int.integrableOn,setIntegral_const,
      smul_eq_mul,mul_one,j_mass a b]
    unfold M row mid u
    ring
  rw [he,add_le_add_iff_left]
  have hc := opposite_means (μ:=volume.restrict (High g l))
    (show Antitone (fun x => -Z g x) from fun _ _ he => neg_le_neg (C_inc g zero_bd he))
    (M_inc hg hh l) hZ.int.neg.integrableOn hM.int.integrableOn
    (by simp only [neg_mul]; exact (hZ.mul hM).int.neg.integrableOn)
  simp only [neg_mul,integral_neg] at hc
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,high_mass a b,← a.t_eq,Z_total a b] at hc
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  unfold highM
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
  linarith only [hc]

lemma loss_full (hl : (l:ℝ)<t g) (hp : u g ≤ rows g l) :
    (u g-area (flipOuter f)/(t g-l))*dM g l ≤ OLoss g l := by
  have he := loss_lower a b hl
  have hc := missing_split a b
  rw [low_zero a b hp,zero_add] at hc
  change dM g l = highM g l at hc
  rw [← hc] at he
  linarith only [he]

lemma loss_partial (hl : (l:ℝ)<t g) (hp : rows g l < u g) :
    (u g-vm f-(q g-t g)*(u g-rows g l)/(t g-l+(u g-rows g l)))*dM g l ≤ OLoss g l := by
  have hh := loss_lower a b hl
  have hp' : 0 ≤ highM g l := integral_nonneg (M_pos a.flat.meas (child_gap a b).1.le)
  have hc := missing_proportion a b hp
  rw [← a.t_eq] at hc
  change _ ≤ _*highM g l at hc
  have ht := add_pos (sub_pos.mpr hl) (sub_pos.mpr hp)
  have hr : (t g-l)*dM g l/(t g-l+(u g-rows g l)) ≤ highM g l :=
    (div_le_iff₀ ht).mpr (hc.trans_eq (mul_comm _ _))
  have hs : vm f < q g-t g := by
    rw [a.q_eq,a.t_eq]
    linarith only [(lt_min_iff.mp a.vm_cap).2,a.active.proj.less]
  have hr' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs.le)
  have hd := missing_nonneg a.flat.meas (child_gap a b).1.le
  have he : (q g-t g)*(u g-rows g l)/(t g-l+(u g-rows g l))*dM g l =
      (q g-t g)*dM g l-(q g-t g)*((t g-l)*dM g l/(t g-l+(u g-rows g l))) := by
    field_simp [ht.ne']
    ring
  rw [sub_mul,he]
  have hml : (t g-l)*dM g l/(t g-l+(u g-rows g l)) ≤ dM g l := by
    rw [div_le_iff₀ ht]
    linarith only [mul_nonneg hd (sub_nonneg.mpr hp.le)]
  linarith only [hh,hr',mul_le_mul_of_nonneg_right (shell_area a b hl) hp',
    mul_le_mul_of_nonneg_left hml (vm_nonneg a.active.sel)]

#print axioms loss_full
#print axioms loss_partial
end Colouring.Continuum.Strip
