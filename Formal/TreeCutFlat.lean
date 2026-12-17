module

public import TreeCutNormalize
public import TreeCutQuadratic

@[expose] public section


noncomputable section
namespace Colouring.Sharp.CutBudget

variable {v t q w W T A B A₀ Aw Q : ℝ} {a : Row}
variable (b : CutBudget v t q w W T A B A₀ Aw Q) (i : Location a t)

include b i

private theorem flat_B (hw : w = t) : B ≤ T*a.B := by
  have ha := b.clipped.trans b.area
  have ha' := ha.trans (add_le_add (b.m_cap i)
    (mul_le_mul (b.k_cap i) (b.delta_cap i) b.d_pos.le i.kp.le))
  have hm := add_nonneg (b.m_pos i) (mul_nonneg i.kp.le (b.d_cap i))
  have hq := div_le_div₀ hm ha' (sq_pos_of_pos Upos)
    (pow_le_pow_left₀ Upos.le b.u_floor 2)
  exact (b.zeroB hw).trans (mul_le_mul_of_nonneg_left (add_le_add_right hq 1) b.Tpos)

omit i in
private theorem flat_area :
    t*A₀*T/(1-q-t)^2 ≤ T*((V/U^2)*W+(V/U)*(q-t)) := by
  have ha : t*A₀ ≤ V*(W+(1-q-t)*(q-t)) := by
    refine (mul_le_mul_of_nonneg_left (b.clipped.trans b.area) b.t_pos.le).trans ?_
    exact mul_le_mul_of_nonneg_right b.t_hi
      (add_nonneg b.Wpos (mul_nonneg b.u_pos.le b.d_pos.le))
  have hr : V/(1-q-t)^2 ≤ V/U^2 :=
    div_le_div_of_nonneg_left Vpos.le (sq_pos_of_pos Upos)
      (pow_le_pow_left₀ Upos.le b.u_floor 2)
  have hs : V/(1-q-t) ≤ V/U := div_le_div_of_nonneg_left Vpos.le Upos b.u_floor
  calc
    _ ≤ V*(W+(1-q-t)*(q-t))*T/(1-q-t)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha b.Tpos) (sq_nonneg _)
    _ = T*((V/(1-q-t)^2)*W+(V/(1-q-t))*(q-t)) := by field_simp [b.u_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hr b.Wpos)
      (mul_le_mul_of_nonneg_right hs b.d_pos.le)) b.Tpos

theorem flat_cost (hw : w = t) : Q ≤ T*(a.zW*W+a.zE*(q-t)) := by
  have hz : (2*W+t*(q-t))*B ≤ (2*W+V*(q-t))*(T*a.B) :=
    mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_right b.t_hi b.d_pos.le) _)
      (b.flat_B i hw) b.Bpos
      (add_nonneg (mul_nonneg (by norm_num) b.Wpos) (mul_nonneg Vpos.le b.d_pos.le))
  unfold Row.zW Row.zE
  linarith only [b.zero hw,hz,b.flat_area]

theorem flat_impossible (hw : w = t) : False := by
  have hh := Row.flat_sum i.valid (div_nonneg b.d_pos.le i.Ep.le)
    (div_nonneg b.Wpos i.Jp.le) (div_nonneg b.Tpos i.Jp.le) b.wv (b.norm_flat i hw)
  rw [mul_div_cancel₀ _ i.Jp.ne',mul_div_cancel₀ _ i.Jp.ne',
      mul_div_cancel₀ _ i.Ep.ne'] at hh
  exact hh.not_ge ((b.curvature_floor i).trans (b.flat_cost i hw))

end Colouring.Sharp.CutBudget
