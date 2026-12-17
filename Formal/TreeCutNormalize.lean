module

public import TreeCutRange

@[expose] public section


/-! Scale by the positive distance v − w from the crossing, without
dividing by either of the areas that can vanish. -/

noncomputable section
namespace Colouring.Sharp.CutBudget

variable {v t q w W T A B A₀ Aw Q : ℝ} {a : Row}
variable (b : CutBudget v t q w W T A B A₀ Aw Q) (i : Location a t)

include b i

private theorem scale_area {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    slope v t * (x/(a.g/y)) ≤ y*x := by
  have hh := mul_le_mul_of_nonneg_right (b.slope_max i) (div_nonneg hx (div_pos i.valid.gp hy).le)
  exact hh.trans (le_of_eq (by field_simp [i.valid.gp.ne']))

private theorem scale_distance {x : ℝ} (hx : 0 ≤ x) :
    slope v t * (x/a.E) ≤ t^2*x := by
  have hh := mul_le_mul_of_nonneg_right (b.slope_ratio i) (div_nonneg hx i.Ep.le)
  exact hh.trans (le_of_eq (by field_simp [i.Ep.ne']))

private theorem normalize {y : ℝ} (hy : 0 < y)
    (h : 0.87*a.l*W+y*T ≤ t^2*(1-q-t)-Sharp.base v) :
    (q-w)/a.E + (w-t)/a.Z + W/a.J + T/(a.g/y) ≤ v-w := by
  have he := b.scale_distance i b.e_nonneg
  have hw : slope v t * (W/a.J) ≤ 0.87*a.l*W :=
    b.scale_area i b.Wpos (mul_pos (by norm_num) i.lp)
  have ht := b.scale_area i b.Tpos hy
  have hz : (w-t)/a.Z = (w-t)/a.E-(w-t) := by
    unfold Row.Z
    field_simp [i.Ep.ne', (sub_pos.mpr i.valid.high).ne']
  rw [hz]
  apply le_of_mul_le_mul_left _ b.slope_pos
  linarith only [he,hw,ht,h,b.scale_distance i b.z_nonneg,slope_id (v:=v) (q:=q) (t:=t)]

theorem norm_flat (hw : w = t) :
    (q-t)/a.E + W/a.J + T/a.J ≤ v-w := by
  have hh := mul_le_mul_of_nonneg_right i.left (add_nonneg b.Wpos b.Tpos)
  have h := b.normalize i (mul_pos (show (0:ℝ) < 0.87 by norm_num) i.lp)
    (by linarith only [hh,b.bound])
  simpa only [hw,sub_self,zero_div,add_zero,Row.J] using h

theorem norm_mid (hw : t < w) :
    (q-w)/a.E + (w-t)/a.Z + W/a.J + T/a.R ≤ v-w := by
  apply b.normalize i i.Lp
  unfold Row.L
  rcases le_total (0.87*a.l) (a.l-a.D*(1+V/U)) with h|h
  · rw [max_eq_right h]
    have h₀ : t*(q-w)/(1-q-t) ≤ V*a.D/U := by
      exact div_le_div₀ (mul_nonneg Vpos.le (b.d_pos.le.trans (b.delta_cap i)))
        (mul_le_mul b.t_hi ((sub_le_sub_left b.left q).trans (b.delta_cap i))
          b.e_nonneg Vpos.le) Upos b.u_floor
    have h₁ : a.l-a.D*(1+V/U) ≤ t-(q-t)-t*(q-w)/(1-q-t) := by
      rw [show V*a.D/U = a.D*(V/U) by ring] at h₀
      linarith only [h₀,b.delta_cap i,i.left]
    linarith only [b.interior hw,mul_le_mul_of_nonneg_right h₁ b.Tpos,
      mul_le_mul_of_nonneg_right i.left b.Wpos]
  · rw [max_eq_left h]
    linarith only [b.bound,mul_le_mul_of_nonneg_right i.left (add_nonneg b.Wpos b.Tpos)]

theorem d_cap : 0 ≤ a.D := b.d_pos.le.trans (b.delta_cap i)
theorem m_cap : W ≤ a.m := (le_add_of_nonneg_right b.Tpos).trans (b.total_cap i)
theorem m_pos : 0 ≤ a.m := b.Wpos.trans (b.m_cap i)
theorem k_cap : 1-q-t ≤ a.k :=
  (le_add_of_nonneg_right b.e_nonneg).trans (b.u_ceil i)
theorem e_cap : q-w ≤ a.D := (sub_le_sub_left b.left q).trans (b.delta_cap i)
theorem z_cap : w-t ≤ a.D := (sub_le_sub_right b.right t).trans (b.delta_cap i)

theorem Aw_cap (hw : t < w) : Aw ≤ a.n := by
  have hh : w+(w-t) ≤ max a.k (V+a.D) :=
    le_max_of_le_right (add_le_add b.w_hi (b.z_cap i))
  have hu : 1-q-t ≤ max a.k (V+a.D) := le_max_of_le_left (b.k_cap i)
  have h₀ : 0 ≤ max a.k (V+a.D) := le_max_of_le_left i.kp.le
  unfold Row.n
  linarith only [b.midA hw,b.m_cap i,mul_le_mul_of_nonneg_right hu b.z_nonneg,
    mul_le_mul_of_nonneg_right hh b.e_nonneg,mul_le_mul_of_nonneg_left (b.delta_cap i) h₀]

end Colouring.Sharp.CutBudget
