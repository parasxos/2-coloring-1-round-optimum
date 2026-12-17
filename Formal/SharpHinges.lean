module

public import SharpOrdered
public import SingleClass

@[expose] public section


/-!
C12. A flat trace at the lower end identifies the positive part of
each degree directly. No upper plateau assumption enters.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ} {s : I}

private theorem incoming_cutoff (hs : (s:ℝ) = 1-τ) {i y : I}
    (h : ∀ᵐ z : I, 0 < z → z < s → f (z,i,y) ≠ true) :
    Tree.incoming (event f) (i,y) ≤ τ := by
  have hh : {z | (z,i,y) ∈ event f} ≤ᵐ[volume] Ici s := by
    filter_upwards [h,volume.ae_ne (0:I)] with z hz hz'
    exact fun e => le_of_not_gt fun h' => hz (lt_of_le_of_ne z.2.1 hz'.symm) h' e
  have he := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono_ae hh)
  rw [unitInterval.volume_Ici,ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2),hs,sub_sub_cancel] at he
  exact he

theorem hinge_from_flat (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1) (hs : (s:ℝ) = 1-τ)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hb : ∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut f → threshold f (x,y) = 0)
    (hflat : Removal.Flat f s) :
    Tree.hingeIn τ (event f) =
      (1-τ)*((lowerCut f:ℝ)*(1-(lowerCut f:ℝ))-area f) := by
  have hi : Integrable (Tree.incoming (event f)) volume := by
    refine Integrable.of_bound (incoming_meas (event_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,Tree.incoming,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hp : Integrable (fun p => max (Tree.incoming (event f) p - τ) 0) volume :=
    (hi.sub (integrable_const _)).sup (integrable_const _)
  rw [Tree.hingeIn, Measure.volume_eq_prod,integral_prod _ hp,← area_layer hf ha,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [low_spectator ha ht hu hb hr,volume.ae_ne (lowerCut f)] with i hi hi'
  rcases lt_or_gt_of_ne hi' with h|h
  · rw [wL,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hi] with y hy
    by_cases hc : (i,y) ∈ leftLow f
    · have he : Tree.incoming (event f) (i,y) = 1 := by
        have h1 : {z | (z,i,y) ∈ event f} =ᵐ[volume] univ := by
          filter_upwards [volume.ae_ne (0:I)] with z hz
          have hz' : 0 < z := lt_of_le_of_ne (show (0:I) ≤ z from z.2.1) hz.symm
          exact iff_of_true (hc.2 _ hz') (mem_univ _)
        exact (measureReal_congr h1).trans probReal_univ
      rw [he,max_eq_left (sub_nonneg.mpr hu.le),L,ind,indicator_of_mem hc,Pi.one_apply,mul_one]
    · have he : Tree.incoming (event f) (i,y) ≤ τ := by
        refine incoming_cutoff hs (Filter.Eventually.of_forall fun z hz hz' => ?_)
        exact mt ((hy h).2 z hz ((show (z:ℝ) < s from hz').trans_eq hs)).mp hc
      rw [max_eq_right (sub_nonpos.mpr he),L,ind,indicator_of_notMem hc,mul_zero]
  · rw [wL_above ha h,mul_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (1:I)] with y hy
    have hy' : y < 1 := lt_of_le_of_ne (show y ≤ (1:I) from y.2.2) hy
    apply max_eq_right
    apply sub_nonpos.mpr
    apply incoming_cutoff hs
    filter_upwards [hflat] with z hz
    intro hz' hzs e
    exact h.not_ge ((threshold_of_bit ha e).trans
      ((threshold_le_upperTrace f z hy').trans_eq (hz hz' hzs)))

theorem Onset.hinges (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    Tree.hingeIn τ (event f) = (1-τ)*(q*(1-q)-area f) ∧
    Tree.hingeOut τ (event f) = (1-τ)*(t*(1-t)-area (flipOuter f)) := by
  let s : I := ⟨1-τ,sub_nonneg.mpr a.lt.le,sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  obtain ⟨hL,hR⟩ := a.low_class hs (a.high_rectangle hs)
  have hr := a.no_ties.and a.response
  obtain ⟨hb,hb'⟩ := a.cuts.2.2.2.2.2
  refine ⟨hinge_from_flat a.meas a.alt a.pos a.lt hs hr hb hL,?_⟩
  rw [← Tree.reverse_hinge]
  exact hinge_from_flat (flipOuter_meas a.meas) (flipOuter_alt a.alt)
    a.pos a.lt hs (flipOuter_strict hr) (fun x y hx hy => hb' y x hy hx) hR

#print axioms Onset.hinges
end Colouring.Continuum
