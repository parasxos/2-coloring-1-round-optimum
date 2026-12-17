module

public import TreeCutRows

@[expose] public section


noncomputable section
namespace Colouring.Sharp.CutBudget

theorem Vpos : 0 < V := by norm_num [V]
theorem Upos : 0 < U := by norm_num [U,V]

structure Location (a : Row) (t : ℝ) : Prop where
  valid : a.Valid
  left : a.l ≤ t
  right : t ≤ a.r

variable {v t q w W T A B A₀ Aw Q : ℝ} {a : Row}
variable (b : CutBudget v t q w W T A B A₀ Aw Q) (i : Location a t)

theorem Location.lp (j : Location a t) : 0 < a.l := by linarith only [j.valid.low]
theorem Location.rp (j : Location a t) : 0 < a.r :=
  j.lp.trans_le (j.left.trans j.right)
theorem Location.kp (j : Location a t) : 0 < a.k := by
  unfold Row.k
  have hh : a.l ≤ V := j.left.trans (j.right.trans j.valid.top)
  unfold V at hh
  linarith
theorem Location.Ep (j : Location a t) : 0 < a.E :=
  div_pos j.valid.gp (sq_pos_of_pos j.rp)
theorem Location.Zp (j : Location a t) : 0 < a.Z :=
  div_pos j.Ep (sub_pos.mpr j.valid.high)
theorem Location.Jp (j : Location a t) : 0 < a.J :=
  div_pos j.valid.gp (mul_pos (by norm_num) j.lp)
theorem Location.Lp (j : Location a t) : 0 < a.L :=
  (mul_pos (show (0:ℝ) < 0.87 by norm_num) j.lp).trans_le (le_max_left _ _)
theorem Location.Rp (j : Location a t) : 0 < a.R := div_pos j.valid.gp j.Lp

include b

theorem wv : 0 < v-w := sub_pos.mpr (b.right.trans_lt b.high)
theorem u_floor : U ≤ 1-q-t := by
  have hv : v ≤ V := b.top
  unfold U
  linarith only [hv,b.unequal,b.high]
theorem u_pos : 0 < 1-q-t := Upos.trans_le b.u_floor
theorem t_pos : 0 < t := by linarith only [b.low]
theorem w_pos : 0 < w := b.t_pos.trans_le b.left
theorem e_nonneg : 0 ≤ q-w := sub_nonneg.mpr b.right
theorem z_nonneg : 0 ≤ w-t := sub_nonneg.mpr b.left
theorem d_pos : 0 < q-t := sub_pos.mpr b.unequal
theorem w_hi : w ≤ V := b.right.trans (b.high.le.trans b.top)
theorem t_hi : t ≤ V := b.left.trans b.w_hi
omit b in
theorem slope_id :
    (v-t)*slope v t = t^2*(1-q-t)-Sharp.base v+t^2*(q-t) := by
  unfold slope Sharp.base
  ring
theorem slope_pos : 0 < slope v t := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (b.unequal.trans b.high).le)
  rw [slope_id (v := v) (q := q) (t := t)]
  exact add_pos_of_nonneg_of_pos
    ((mul_nonneg (mul_nonneg (by norm_num) b.t_pos.le)
      (add_nonneg b.Wpos b.Tpos)).trans b.bound) (mul_pos (sq_pos_of_pos b.t_pos) b.d_pos)

include i

theorem u_ceil : 1-q-t+(q-w) ≤ a.k := by
  unfold Row.k
  linarith only [i.left,b.left]

theorem slope_max : slope v t ≤ a.g := by
  have hv : v ≤ V := b.top
  have h₁ : 0 ≤ 2*(V+v+t)-1 := by linarith only [hv,b.low,b.unequal,b.high]
  have h₂ : 0 ≤ 2*(V+a.r+t)-1 := by linarith only [hv,i.right,b.low,b.unequal,b.high]
  unfold Row.g slope
  linarith only [mul_nonneg (sub_nonneg.mpr hv) h₁,mul_nonneg (sub_nonneg.mpr i.right) h₂]

theorem slope_ratio : slope v t ≤ a.E*t^2 := by
  have hv : v ≤ V := b.top
  have h₁ : 0 ≤ 2*(V+v+t)-1 := by linarith only [hv,b.low,b.unequal,b.high]
  have h₂ : slope v t ≤ slope V t := by
    unfold slope
    linarith only [mul_nonneg (sub_nonneg.mpr hv) h₁]
  apply h₂.trans
  rw [Row.E, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos i.rp)]
  have tp := b.t_pos
  have rp := i.rp
  have vp := Vpos
  have h₃ : 0 ≤ (1-2*V)*(a.r-t)*(V*(a.r+t)+a.r*t) :=
    mul_nonneg (mul_nonneg Upos.le (sub_nonneg.mpr i.right)) (by positivity)
  unfold Row.g slope
  linarith only [h₃]

theorem delta_cap : q-t ≤ a.D := by
  have h₀ : 0 ≤ t^2*(1-q-t)-Sharp.base v :=
    (mul_nonneg (mul_nonneg (by norm_num) b.t_pos.le)
      (add_nonneg b.Wpos b.Tpos)).trans b.bound
  have h₁ := mul_le_mul_of_nonneg_left (b.slope_ratio i)
    (sub_nonneg.mpr (b.unequal.trans b.high).le)
  have h₂ : v-t ≤ V-a.l := sub_le_sub b.top i.left
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg i.Ep.le (sq_nonneg t))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos b.t_pos)
  unfold Row.D
  linarith only [h₀,h₁,h₃,slope_id (v := v) (q := q) (t := t)]

theorem total_cap : W+T ≤ a.m := by
  refine le_min b.total.le ?_
  rw [Row.J,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) i.lp)]
  have hu : v-t ≤ V-a.l := sub_le_sub b.top i.left
  have h₁ := mul_le_mul (b.slope_max i) hu (sub_nonneg.mpr (b.unequal.trans b.high).le)
    i.valid.gp.le
  have h₂ := mul_le_mul_of_nonneg_right i.left (add_nonneg b.Wpos b.Tpos)
  linarith only [h₁,h₂,b.bound,slope_id (v := v) (q := q) (t := t),mul_nonneg (sq_nonneg t) b.d_pos.le]

theorem curvature_floor : a.c*(v-w)^2 ≤ Q := by
  have h₁ : 1-2*w ≤ a.k := by unfold Row.k; linarith only [i.left,b.left]
  have h₂ : a.k ≤ 0.42 := by unfold Row.k; linarith only [i.valid.low]
  have h₃ : 0 ≤ 1/4-0.068*(a.k+(1-2*w)+2*0.2554) := by linarith only [h₁,h₂]
  have h₄ : 0 ≤ 1/2-0.068*(2*(1-2*w)+3*(0.2554+(1-2*v))) := by
    linarith only [h₁,h₂,b.base]
  have hh : cutCurvature a.k 0.2554 ≤ cutCurvature (1-2*w) (1-2*v) := by
    unfold cutCurvature
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) h₃,mul_nonneg (sub_nonneg.mpr b.base) h₄]
  unfold Row.c
  linarith only [b.lower,mul_le_mul_of_nonneg_left hh (sq_nonneg (v-w))]

end Colouring.Sharp.CutBudget
