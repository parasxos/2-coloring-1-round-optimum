module

public import Mathlib

@[expose] public section


/-! W12 and W18. The mixed discriminant forces both nonnegative
widths to vanish. All quantities here can be left in ambient units. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {X Y q s m K C A B r v : ℝ}

private lemma vanish {Z l n T R:ℝ} (hR:0<R) (hC:0≤C) (hZ:C<R-Z) (hu:0≤T)
    (ht:R^2*T ≤ 4*R*l*n+4*Z*l^2) (hd:(l+n)^2≤C*T) : l+n=0 := by
  by_contra hn
  have hh : 0<T := lt_of_le_of_ne hu (by
    intro h
    rw [←h,mul_zero] at hd
    exact (sq_pos_of_ne_zero hn).not_ge hd)
  have he := mul_lt_mul_of_pos_left (hd.trans_lt (mul_lt_mul_of_pos_right hZ hh)) (sq_pos_of_pos hR)
  linarith only [he,mul_le_mul_of_nonneg_left ht (hC.trans hZ.le),sq_nonneg (R*(l-n)-2*Z*l)]

theorem discriminant (hm:0< m) (hk:m<K) (hX:0<X) (hY:0<Y)
    (hx:X≤q) (hy:Y≤q) (hc:0≤C) (ha:0≤A) (hb:0≤B) (hs:A+B≤ s)
    (hr:0≤r) (hv:0≤v)
    (hC:C<X*Y-s*q^2/(4*m*(K-m)))
    (hd:(X*v+Y*r)^2 ≤ C*(4*r*v+(A*v^2+B*r^2)/(m*(K-m)))) : r=0 ∧ v=0 := by
  let R := X*Y
  let Z := s*q^2/(4*m*(K-m))
  let l := X*v
  let n := Y*r
  let T := 4*r*v+(A*v^2+B*r^2)/(m*(K-m))
  have hl : 0≤l := mul_nonneg hX.le hv
  have hn : 0≤n := mul_nonneg hY.le hr
  have hR : 0<R := mul_pos hX hY
  have hK := sub_pos.mpr hk
  have hT : 0≤T := by unfold T;positivity
  have hh : R^2*T ≤ 4*R*l*n+4*Z*max l n^2 := by
    have hl' : R^2*v^2 ≤ q^2*(max l n)^2 := by
      rw [←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hR.le hv)
        (by rw [show R*v=Y*l by unfold R l;ring]
            exact mul_le_mul hy (le_max_left _ _) hl (hY.le.trans hy)) 2
    have hn' : R^2*r^2 ≤ q^2*(max l n)^2 := by
      rw [←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hR.le hr)
        (by rw [show R*r=X*n by unfold R n;ring]
            exact mul_le_mul hx (le_max_right _ _) hn (hX.le.trans hx)) 2
    have he : R^2*(A*v^2+B*r^2)≤ s*q^2*(max l n)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hl' ha,mul_le_mul_of_nonneg_left hn' hb,
        mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg q) (sq_nonneg (max l n)))]
    have hi : R^2*(4*r*v)=4*R*l*n := by unfold R l n;ring
    unfold T
    rw [mul_add,hi]
    refine add_le_add le_rfl ?_
    unfold Z
    field_simp
    linarith only [he]
  have hw : l+n=0 := by
    rcases le_total n l with h|h
    · rw [max_eq_left h] at hh
      exact vanish hR hc hC hT hh hd
    rw [max_eq_right h,show 4*R*l*n=4*R*n*l by ring] at hh
    rw [add_comm]
    exact vanish hR hc hC hT hh (by rw [add_comm];exact hd)
  exact ⟨(mul_eq_zero.mp (show n=0 by linarith only [hl,hn,hw])).resolve_left hY.ne',
    (mul_eq_zero.mp (show l=0 by linarith only [hl,hn,hw])).resolve_left hX.ne'⟩

#print axioms discriminant
end Colouring.Continuum.Residual.Localize
