module

public import GapSpike

@[expose] public section


/-! A02. Bound the total secondary charge in units of the squared
gap. The mixed products e z are paid once. -/
noncomputable section
namespace Colouring.SmallGap
variable {q t u w A B x v μ ρ α β δ L c : ℝ}
namespace Window

theorem coarse (h : Window q t u w A B 1)
    (ha : 1+q/u+(q-t)/t ≤ α)
    (hb : q^2/u+q*(q-t)/t ≤ β)
    (hm : max (1-3*t) 0 ≤ μ)
    (hr : q^2/2+(1-2*t)^2/128+(q-t)^2+μ*q/4 ≤ ρ) :
    bill q t u w A B 1 ≤ α*A*B+β*(q-t)*B+μ*(q-t)*A+ρ*(q-t)^2 := by
  let z := w-t
  let e := q-w
  let D := q-t
  have hp := (le_max_right _ _).trans hm
  have hb' : 0 ≤ β := (add_nonneg (div_nonneg (sq_nonneg _) h.up.le)
    (div_nonneg (mul_nonneg h.qp.le h.dp) h.tp.le)).trans hb
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hb h.wz h.zp hb') h.Bp
  have h₂ : max (1-3*t) 0*z*(A+w*e) ≤ μ*D*A+μ*q/4*D^2 := by
    have hg : z*e ≤ D^2/4 := by unfold z e D; linarith only [sq_nonneg (q+t-2*w)]
    have hi := mul_le_mul_of_nonneg_right hm
      (mul_nonneg h.zp (add_nonneg h.Ap (mul_nonneg h.wp.le h.ep)))
    dsimp only [z,e,D] at *
    linarith only [hi,mul_le_mul_of_nonneg_right h.wz (mul_nonneg hp h.Ap),
      mul_le_mul_of_nonneg_left hg (mul_nonneg hp h.qp.le),
      mul_le_mul_of_nonneg_right h.right (mul_nonneg hp (mul_nonneg h.zp h.ep))]
  have h₃ : (q^2/2+(1-2*t)^2/128+D^2)*z^2+z*(D-z)*q*t ≤
      (q^2/2+(1-2*t)^2/128+D^2)*D^2 := by
    have hh : z^2 ≤ D^2 := pow_le_pow_left₀ h.zp h.wz 2
    have hg : q*t ≤ q^2 := by
      linarith only [mul_nonneg h.qp.le h.dp]
    have he : 0 ≤ z*(D-z) := mul_nonneg h.zp (sub_nonneg.mpr h.wz)
    linarith only [mul_le_mul_of_nonneg_left hg he,
      mul_nonneg (sq_nonneg (D-z)) (sq_nonneg q),
      mul_le_mul_of_nonneg_left hh (sq_nonneg (1-2*t)),
      mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
  have he := h.collect
  dsimp only at he
  rw [one_mul (q^2)] at he
  dsimp only [z,e,D] at *
  linarith only [he,h₁,h₂,h₃,mul_le_mul_of_nonneg_right ha (mul_nonneg h.Ap h.Bp),
    mul_le_mul_of_nonneg_right hr (sq_nonneg (q-t))]
end Window

theorem exclude_box (h : Window q t u w A B 1) (hx : x = v-(q+t)/2) (hx' : 0 < x)
    (hd : q-t ≤ δ*x) (hδ : δ ≤ 2) (hc : 0 ≤ c) (hc' : c ≤ curvature t)
    (ha : 0 < α) (hb : 0 ≤ β) (hm : 0 ≤ μ) (hr : 0 ≤ ρ) (hs : A+B ≤ L*x)
    (he : 4*α*(μ*δ*L+ρ*δ^2)+(α*L+β*δ)^2 < 4*α*c*(1-δ/2)^2)
    (hu : bill q t u w A B 1 ≤ α*A*B+β*(q-t)*B+μ*(q-t)*A+ρ*(q-t)^2)
    (hl : curvature t*(max (v-w) 0)^2 ≤ bill q t u w A B 1) : False := by
  have h₁ : c*((1-δ/2)*x)^2 ≤ bill q t u w A B 1 := by
    refine le_trans ?_ hl
    have hw : (1-δ/2)*x ≤ max (v-w) 0 := by
      linarith only [h.right,hx,hd,le_max_left (v-w) 0]
    exact mul_le_mul hc' (pow_le_pow_left₀ (mul_nonneg (by linarith) hx'.le) hw 2)
      (sq_nonneg _) (hc.trans hc')
  have h₂ : α*A*B+β*(q-t)*B ≤ (α*L+β*δ)*x*B-α*B^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg ha.le h.Bp),
      mul_le_mul_of_nonneg_right hd (mul_nonneg hb h.Bp)]
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hd
    (show A ≤ L*x by linarith only [hs,h.Bp]) h.Ap (h.dp.trans hd)) hm
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.dp hd 2) hr
  have h₅ : c*((1-δ/2)*x)^2 ≤ (α*L+β*δ)*x*B-α*B^2 + (μ*δ*L+ρ*δ^2)*x^2 := by
    linarith only [h₁,hu,h₂,h₃,h₄]
  linarith only [mul_le_mul_of_nonneg_left h₅ ha.le,
    mul_lt_mul_of_pos_right he (sq_pos_of_pos hx'),sq_nonneg ((α*L+β*δ)*x-2*α*B)]

#print axioms Window.coarse
#print axioms exclude_box
end Colouring.SmallGap
