module

public import TreeCutFlat
public import TreeCutCore

@[expose] public section


/-! E07 and P02. Scalar exclusion by the common six rational rows,
including the degenerate clipped crossing. -/

noncomputable section
namespace Colouring.Sharp.CutBudget

variable {v t q w W T A B A₀ Aw Q : ℝ} {a : Row}
variable (b : CutBudget v t q w W T A B A₀ Aw Q) (i : Location a t)

include b i

private theorem ordinary_rem (hw : t < w) (hc : a.strong = false) :
    (w-t)*Aw*(max (1-w-t) t-t) + (w-t)^4 ≤
    (a.b*a.k+a.D^2)*(w-t)^2 + (a.b*(V+a.D))*(w-t)*(q-w) + a.b*(w-t)*W := by
  have hp : 0 ≤ a.b := by rw [Row.b,hc]; exact le_max_right _ _
  have hb : max (1-w-t) t-t ≤ a.b := by
    have hh : 1-3*a.l ≤ a.b := by rw [Row.b,hc]; exact le_max_left _ _
    exact sub_le_iff_le_add.mpr (max_le
      (by linarith only [hh,i.left,b.left]) (by linarith only [hp]))
  have h₀ : Aw ≤ W+a.k*(w-t)+(V+a.D)*(q-w) :=
    (b.midA hw).trans (add_le_add (add_le_add_right
      (mul_le_mul_of_nonneg_right (b.k_cap i) b.z_nonneg) _)
      (mul_le_mul_of_nonneg_right (add_le_add b.w_hi (b.z_cap i)) b.e_nonneg))
  have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg b.z_nonneg b.Awpos)
  have h₂ := mul_le_mul_of_nonneg_left h₀ (mul_nonneg b.z_nonneg hp)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.z_nonneg (b.z_cap i) 2)
    (sq_nonneg (w-t))
  linarith only [h₁,h₂,h₃]

private theorem strong_rem (hw : t < w) :
    -0.095*((1-q-t)-T/t)*(w-t)^2 + (1.25*(w-t)^2+11*(w-t)*Aw)^2/3 ≤
    ((1.25*a.D+11*a.n)^2/3-0.095*U)*(w-t)^2+0.095*a.D/a.l*(w-t)*T := by
  have h₀ : 0 ≤ 1.25*(w-t)+11*Aw :=
    add_nonneg (mul_nonneg (by norm_num) b.z_nonneg) (mul_nonneg (by norm_num) b.Awpos)
  have h₁ : 1.25*(w-t)+11*Aw ≤ 1.25*a.D+11*a.n := by
    linarith only [b.z_cap i,b.Aw_cap i hw]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg (w-t))
  have h₃ := div_le_div₀ (b.d_cap i) (b.z_cap i) i.lp i.left
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg b.z_nonneg b.Tpos)
  have h₅ : (w-t)/t*((w-t)*T) = T/t*(w-t)^2 := by ring
  have h₆ : 0.095*a.D/a.l = 0.095*(a.D/a.l) := by ring
  rw [h₅] at h₄
  rw [h₆]
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right b.u_floor (sq_nonneg (w-t))]

theorem mid_cost (hw : t < w) :
    Q ≤ a.zz*(w-t)^2+a.ze*(w-t)*(q-w)+a.b*(w-t)*W+
      a.zt*(w-t)*T+a.et*(q-w)*T+a.wt*W*T := by
  have hu : U ≤ 1-w-t := b.u_floor.trans (by linarith only [b.right])
  unfold Row.zz Row.ze Row.zt
  cases h : a.strong with
  | false =>
    have hm : U ≤ max (1-w-t) t := le_max_of_le_left hu
    have ho := b.ordinary hw
    dsimp only at ho
    have hh : (w-t)*Aw*B/(max (1-w-t) t) = (w-t)*Aw*(B/(max (1-w-t) t)) := by ring
    have hx := b.common_cost i hw hm
    rw [hh] at hx
    simp only [Bool.false_eq_true, ite_false]
    linarith only [ho,hx,b.ordinary_rem i hw h]
  | true =>
    have ho := b.strong hw (i.valid.need h |>.trans i.left)
    dsimp only at ho
    have hb : a.b = 0 := by simp [Row.b,h]
    simp only [hb, ite_true]
    linarith only [ho,b.common_cost i hw hu,b.strong_rem i hw]

theorem mid_impossible (hw : t < w) : False := by
  have hh := Row.mid_sum i.valid (div_pos (sub_pos.mpr hw) i.Zp)
    (div_nonneg b.e_nonneg i.Ep.le) (div_nonneg b.Wpos i.Jp.le)
    (div_nonneg b.Tpos i.Rp.le) (b.norm_mid i hw)
  rw [mul_div_cancel₀ _ i.Zp.ne',mul_div_cancel₀ _ i.Ep.ne',
      mul_div_cancel₀ _ i.Jp.ne',mul_div_cancel₀ _ i.Rp.ne'] at hh
  exact hh.not_ge ((b.curvature_floor i).trans (b.mid_cost i hw))

omit i in
theorem impossible : False := by
  obtain ⟨a,ha,hl,hr⟩ := Row.select b.low ((b.unequal.trans b.high).trans_le b.top)
  have j : Location a t := ⟨ha,hl,hr⟩
  rcases b.left.eq_or_lt with h|h
  · exact b.flat_impossible j h.symm
  · exact b.mid_impossible j h

#print axioms impossible

end Colouring.Sharp.CutBudget
