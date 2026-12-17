module

public import StrictReverseTail
public import SharpProjectionTail

@[expose] public section


/-! P01, P05 and P07. The positive part handles the two orders of the
endpoint traces without requiring any value at a plateau boundary. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau
variable {f : Rule}

theorem projected_right (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0) :
    right f ≤ d f*(max (1-upperCut (flipOuter f)-q f) 0 *
      max (t f-(1-upperCut f)) 0 + overflow f) := by
  let l : I := ⟨upperCut f,upperCut_box f⟩
  let R := Ioo (edge f) (1:I)
  let L := Ioo (edge f) l
  let c := max (1-upperCut (flipOuter f)-q f) 0
  let g := L.indicator (fun _ => c)
  have ig : Integrable g volume := (integrable_const c).indicator measurableSet_Ioo
  have ie := exc_int f
  have hd : 0 ≤ d f := (tailWidth_box _ _).1
  have h : right f ≤ ∫ x in R, d f*(g x+exc f x) := by
    refine setIntegral_mono_on_ae (curve_int ha).integrableOn
      ((ig.add ie).const_mul _).integrableOn measurableSet_Ioo ?_
    filter_upwards [volume.ae_ne l] with x hx
    intro hp
    rcases hx.lt_or_gt with he|he
    · have hy : 1-upperCut f < (σ x:ℝ) :=
        sub_lt_sub_left (show (x:ℝ) < upperCut f from he) _
      have h₁ : b f x ≤ 1-upperCut (flipOuter f) :=
        projection_tail (flipOuter_meas hf) (flipOuter_alt ha)
          (flipOuter_minimal hf hm) (flip_plateau_pos hn) (x:=σ x)
          (lt_of_le_of_lt (min_le_right _ _) hy)
      rw [show g x = c from indicator_of_mem (show x ∈ L from ⟨hp.1,he⟩) _]
      exact (residual_product ha hp).trans (mul_le_mul_of_nonneg_left
        (add_le_add (max_le_max (sub_le_sub_right h₁ _) le_rfl) le_rfl) hd)
    rw [tail_short ha hp he,show g x = 0 from
      indicator_of_notMem (show x ∉ L from fun h => he.not_gt h.2) _,zero_add]
    exact mul_nonneg hd measureReal_nonneg
  have sub : L ⊆ R := fun _ h => ⟨h.1,h.2.trans_le l.2.2⟩
  have len : volume.real L = max (t f-(1-upperCut f)) 0 := by
    rw [measureReal_def,unitInterval.volume_Ioo,ENNReal.toReal_ofReal']
    change max (upperCut f-(1-t f)) 0 = _
    congr 1
    ring
  unfold g at h
  rw [integral_const_mul,integral_add ig.integrableOn ie.integrableOn,exc_eq ha,
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right sub,
    setIntegral_const,smul_eq_mul,len,mul_comm (max (t f-(1-upperCut f)) 0)] at h
  exact h

theorem normal_right (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0)
    (h : t f ≤ 1-upperCut f ∨ 1-upperCut (flipOuter f) ≤ q f) :
    right f ≤ d f*overflow f := by
  have he := projected_right hf ha hm hn
  rcases h with h|h
  · rwa [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_add] at he
  · rwa [max_eq_right (sub_nonpos.mpr h),zero_mul,zero_add] at he

theorem oriented_right (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0)
    (h : 1-upperCut f ≤ t f) (h' : q f ≤ 1-upperCut (flipOuter f)) :
    right f ≤ d f*((1-upperCut (flipOuter f)-q f)*(t f-(1-upperCut f))+overflow f) := by
  have he := projected_right hf ha hm hn
  rwa [max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h')] at he

#print axioms normal_right
#print axioms oriented_right
end Colouring.Continuum.ZPlateau
