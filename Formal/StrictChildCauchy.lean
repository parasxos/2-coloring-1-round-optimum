module

public import StrictChildPrice

@[expose] public section


/-! E05. Integrate the shell charge without a measurable selection
of witnesses for the missing rows. This works also at zero loss. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

private lemma close_quad {Y T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hY : 0 < Y)
    (h : ∀ z : ℝ, 0 ≤ z → 2*z*Y ≤ L+z^2*T) : Y^2 ≤ T*L := by
  rcases hT.eq_or_lt with e|e
  · have k := h ((L+1)/Y) (by positivity)
    rw [← e,mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hY.ne'] at k
    linarith
  have k := h (Y/T) (by positivity)
  field_simp at k
  linarith

theorem charge_sum {f : Rule} {r : I} {τ A B C : ℝ} {w : I → ℝ}
    (hf : Measurable f) (ht : 0 < τ) (hr : r < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (h : ∀ t ≤ r, ∃ d : ℝ, C*d^2 ≤ raw f τ t ∧ w t ≤ A*d+B*raw f τ t) :
    (∫ t in Iic r, w t) ≤ A*Real.sqrt ((r:ℝ)*loss f τ/C) + B*loss f τ := by
  have hL := loss_nonneg hf ht
  have hp := r.2.1
  by_cases hw : IntegrableOn w (Iic r) volume
  swap
  · rw [integral_undef hw]; positivity
  obtain ⟨i,u⟩ := raw_sum hf ht hr
  let Y := (∫ t in Iic r, w t) - B*loss f τ
  rw [← sub_le_iff_le_add]
  change Y ≤ _
  rcases le_or_gt Y 0 with k|k
  · exact k.trans (by positivity)
  have he (z : ℝ) (hz : 0 ≤ z) : 2*z*Y ≤ loss f τ/C + z^2*((r:ℝ)*A^2) := by
    have le : (∫ t in Iic r, 2*z*w t) ≤
        ∫ t in Iic r, (1/C + 2*z*B)*raw f τ t + z^2*A^2 := by
      refine setIntegral_mono_on (hw.const_mul _)
        ((i.const_mul _).add (integrable_const _)) measurableSet_Iic ?_
      intro t e
      obtain ⟨d,h₁,h₂⟩ := h t e
      have l : d^2 ≤ 1/C*raw f τ t := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ hC,mul_comm]
        exact h₁
      linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*z by positivity),
        l,sq_nonneg (z*A-d)]
    rw [integral_const_mul,integral_add (i.const_mul _) (integrable_const _),
      integral_const_mul,setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Iic,
      ENNReal.toReal_ofReal hp] at le
    unfold Y
    rw [div_eq_inv_mul,← one_div]
    linarith only [le,mul_le_mul_of_nonneg_left u (show 0 ≤ 1/C+2*z*B by positivity)]
  have l := close_quad (show 0 ≤ (r:ℝ)*A^2 by positivity) (div_nonneg hL hC.le) k he
  apply (sq_le_sq₀ k.le (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact l.trans_eq (by ring)

#print axioms charge_sum
end Colouring.Continuum.Child
