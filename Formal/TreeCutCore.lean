module

public import TreeCutNormalize

@[expose] public section


/-! Common terms of the two comparison inequalities at an interior
crossing. The terms involving the mass B are bounded together with
the overflow correction. -/

noncomputable section
namespace Colouring.Sharp.CutBudget

variable {v t q w W T A B A₀ Aw Q : ℝ} {a : Row}
variable (b : CutBudget v t q w W T A B A₀ Aw Q) (i : Location a t)

include b

private theorem outer :
    w*((q+t)*(q-w)+A₀+w*(w-t))*T/(1-q-t) ≤
      V/U*(W+(q-w))*T + V*(1+V/U)*(w-t)*T := by
  let L := W+(q-w)+V*(w-t)
  have hl : 0 ≤ L := add_nonneg (add_nonneg b.Wpos b.e_nonneg)
    (mul_nonneg Vpos.le b.z_nonneg)
  have h₁ : (q+t)*(q-w)+A₀+w*(w-t) ≤ L+(1-q-t)*(w-t) := by
    unfold L
    linarith only [b.clipped,b.area,mul_le_mul_of_nonneg_right b.w_hi b.z_nonneg]
  have h₂ : w/(1-q-t) ≤ V/U := div_le_div₀ Vpos.le b.w_hi Upos b.u_floor
  calc
    _ ≤ w*(L+(1-q-t)*(w-t))*T/(1-q-t) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ b.w_pos.le) b.Tpos) b.u_pos.le
    _ = (w/(1-q-t)*L+w*(w-t))*T := by field_simp [b.u_pos.ne']
    _ ≤ (V/U*L+V*(w-t))*T := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right h₂ hl)
        (mul_le_mul_of_nonneg_right b.w_hi b.z_nonneg)) b.Tpos
    _ = _ := by unfold L; ring

include i

theorem ratio : (q-w)/(1-q-t) ≤ a.D/U :=
  div_le_div₀ (b.d_cap i) (b.e_cap i) Upos b.u_floor

private theorem paired (hw : t < w) :
    A*B ≤ (1+a.D/U)*W*T + a.k*(q-t)*T := by
  have ha := add_nonneg b.Wpos (mul_nonneg b.u_pos.le b.d_pos.le)
  calc
    _ ≤ (W+(1-q-t)*(q-t))*(T*(1+(q-w)/(1-q-t))) := mul_le_mul b.area (b.midB hw) b.Bpos ha
    _ = (1+(q-w)/(1-q-t))*W*T + (1-q-t+(q-w))*(q-t)*T := by field_simp [b.u_pos.ne']
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (b.ratio i) (mul_nonneg b.Wpos b.Tpos),
        mul_le_mul_of_nonneg_right (b.u_ceil i) (mul_nonneg b.d_pos.le b.Tpos)]

private theorem diagonal :
    (w^2/2+(1-2*w)^2/128)*(w-t)^2 ≤ a.baseZZ*(w-t)^2 := by
  have hh : 1-2*w ≤ a.k := by unfold Row.k; linarith only [i.left,b.left]
  have hl : 0 ≤ 1-2*w := Upos.le.trans (by unfold U; linarith only [b.w_hi])
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Row.baseZZ
  linarith only [pow_le_pow_left₀ b.w_pos.le b.w_hi 2,pow_le_pow_left₀ hl hh 2]

private theorem mixed {M : ℝ} (hw : t < w) (hm : U ≤ M) :
    (w-t)*Aw*B/M ≤ a.n*(1+a.D/U)/U*(w-t)*T := by
  have hb : B ≤ T*(1+a.D/U) :=
    (b.midB hw).trans (mul_le_mul_of_nonneg_left (add_le_add_right (b.ratio i) _) b.Tpos)
  have hu := mul_le_mul_of_nonneg_left (b.Aw_cap i hw) b.z_nonneg
  have hz := mul_nonneg b.z_nonneg b.Awpos
  have hh := mul_le_mul hu hb b.Bpos (hz.trans hu)
  exact (div_le_div₀ ((mul_nonneg hz b.Bpos).trans hh) hh Upos hm).trans (le_of_eq (by ring))

theorem common_cost {M : ℝ} (hw : t < w) (hm : U ≤ M) :
    cutCore t q w A B A₀ T + (w-t)*Aw*B/M ≤
    a.baseZZ*(w-t)^2 + V^2*(w-t)*(q-w) + a.baseZT*(w-t)*T +
      a.et*(q-w)*T + a.wt*W*T := by
  have h₁ : w*t ≤ V^2 := by
    rw [sq]
    exact mul_le_mul b.w_hi b.t_hi b.t_pos.le Vpos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg b.e_nonneg b.z_nonneg)
  have h₃ : (a.D+V)/U = a.D/U+V/U := add_div _ _ _
  unfold cutCore Row.et Row.wt Row.baseZT
  rw [h₃]
  linarith only [h₂,b.diagonal i,b.mixed i hw hm,b.outer,b.paired i hw]

end Colouring.Sharp.CutBudget
