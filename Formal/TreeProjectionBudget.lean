module

public import Mathlib

@[expose] public section


/-! P08. Normalize both area errors against the same available
deficit. A sharper estimate is needed near the upper end of q+t. -/

noncomputable section
namespace Colouring.Sharp

structure BandData (q t u a b A B e X κ : ℝ) : Prop where
  tp : 0 < t
  order : t < q
  sum : u = 1-q-t
  room : 0.254 < u
  low : 0.58 < q+t
  high : q+t < 0.746
  apo : t < a
  bpo : 0 < b
  bq : b < q
  Ap : 0 ≤ A
  Bp : 0 ≤ B
  kv : 0.03536 < κ
  basic : κ ≤ 2*(q*t*u)
  area : A < (q-b)*u
  total : κ ≤ u*(t+b)*(q-b) - (t+b)*(q-b)*A/q - (q-b-A/u)*B
  gap : (1-a-q)*(q-b) ≤ A
  edge : e ≤ q-t+B/(a-t)
  lower : q ≤ X
  xcap : (X-q)*(q-e) ≤ A

namespace BandData

def eps (q t b : ℝ) := (b-(q-t)/2)/(q+t)
def funds (q t u b A B : ℝ) := A/(q*u)+0.88*B/(u*(t+b))
def mass (q t u : ℝ) := u*(q+t)^2/4
def cut (q t u b : ℝ) := u*(t+b)*(q-b)

variable {q t u a b A B e X κ : ℝ} (h : BandData q t u a b A B e X κ)
include h

theorem qp : 0 < q := h.tp.trans h.order
theorem up : 0 < u := by linarith only [h.room]
theorem cut_pos : 0 < cut q t u b :=
  mul_pos (mul_pos h.up (add_pos h.tp h.bpo)) (sub_pos.mpr h.bq)
theorem mass_pos : 0 < mass q t u :=
  div_pos (mul_pos h.up (sq_pos_of_pos (add_pos h.qp h.tp))) (by norm_num)
theorem funds_pos : 0 ≤ funds q t u b A B :=
  add_nonneg (div_nonneg h.Ap (mul_pos h.qp h.up).le)
    (div_nonneg (mul_nonneg (by norm_num) h.Bp) (mul_pos h.up (add_pos h.tp h.bpo)).le)
theorem mass_bound : 0.954*mass q t u < κ := by
  have he : mass q t u ≤ 1/27 := by
    unfold mass
    rw [show q+t = 1-u by linarith only [h.sum]]
    linarith only [mul_nonneg (sq_nonneg (u-1/3)) (show 0 ≤ 4/3-u by linarith only [h.sum,h.low])]
  linarith only [he,h.kv]
theorem mass_sharp (hu : u < 0.28) : 0.974*mass q t u < κ := by
  have he : mass q t u ≤ 0.036288 := by
    unfold mass
    rw [show q+t = 1-u by linarith only [h.sum]]
    have hp : 0 ≤ 1-2*(0.28+u)+(0.28^2+0.28*u+u^2) := by
      linarith only [hu,h.room,sq_nonneg (u-0.254)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu.le) hp]
  linarith only [he,h.kv]
theorem cut_eq :
    cut q t u b = mass q t u * (1-4*(eps q t b)^2) := by
  unfold cut mass eps
  field_simp [(add_pos h.qp h.tp).ne']
  ring
theorem cut_le : cut q t u b ≤ mass q t u := by
  rw [h.cut_eq]
  linarith only [mul_nonneg h.mass_pos.le (sq_nonneg (eps q t b))]
theorem first_charge :
    κ ≤ cut q t u b * (1-A/(q*u)) := by
  have ha := (div_lt_iff₀ h.up).mpr h.area
  have h₀ := mul_nonneg (sub_nonneg.mpr ha.le) h.Bp
  have he : cut q t u b * (A/(q*u)) = (t+b)*(q-b)*A/q := by
    unfold cut
    field_simp [h.up.ne']
  rw [mul_one_sub,he]
  unfold cut
  linarith only [h.total,h₀]
theorem charge : κ ≤ cut q t u b :=
  h.first_charge.trans (mul_le_of_le_one_right h.cut_pos.le
    (sub_le_self _ (div_nonneg h.Ap (mul_pos h.qp h.up).le)))
theorem area_cap : A < 0.046*q*u := by
  have hh : 0.954*cut q t u b < cut q t u b*(1-A/(q*u)) :=
    (mul_le_mul_of_nonneg_left h.cut_le (by norm_num : (0:ℝ) ≤ 0.954)).trans_lt
      (h.mass_bound.trans_le h.first_charge)
  have he : A/(q*u) < 0.046 := by
    apply lt_of_mul_lt_mul_left _ h.cut_pos.le
    linarith only [hh]
  rw [mul_assoc]
  exact (div_lt_iff₀ (mul_pos h.qp h.up)).mp he
theorem eps_bound : |eps q t b| < 0.108 := by
  have hc := h.mass_bound.trans_le h.charge
  rw [h.cut_eq] at hc
  by_contra! hz
  have hh := pow_le_pow_left₀ (by norm_num) hz 2
  rw [sq_abs] at hh
  linarith only [hc,mul_le_mul_of_nonneg_left hh h.mass_pos.le,h.mass_pos]
theorem bcap : b < 0.608*q-0.392*t := by
  have he := (div_lt_iff₀ (add_pos h.qp h.tp)).mp
    (lt_of_le_of_lt (le_abs_self _) h.eps_bound)
  linarith only [he]
theorem qgap : 0.392*q < q-b := by linarith only [h.bcap,h.tp]
theorem ratio : 0.16*q < t := by
  have he := h.mass_bound.trans_le h.basic
  unfold mass at he
  by_contra! h'
  have hg := mul_nonneg (sub_nonneg.mpr h') h.qp.le
  linarith only [he,mul_nonneg h.up.le hg,
    mul_nonneg h.up.le (sq_nonneg (t-0.16*q)),mul_pos h.up (sq_pos_of_pos h.qp)]
theorem slack : A < 0.12*(q-b)*u := by
  linarith only [h.area_cap,mul_lt_mul_of_pos_right h.qgap h.up,mul_pos h.qp h.up]
theorem acap : 0.88*u < a-t := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr h.bq).le
  have he : a-t = u-(1-a-q) := by linarith only [h.sum]
  rw [he]
  linarith only [h.gap,h.slack]
theorem both : κ ≤ cut q t u b*(1-funds q t u b A B) := by
  have h₁ : 0.88*(q-b) ≤ q-b-A/u := by
    linarith only [(div_lt_iff₀ h.up).mpr h.slack]
  have h₂ : cut q t u b*funds q t u b A B = (t+b)*(q-b)*A/q + 0.88*(q-b)*B := by
    unfold cut funds
    field_simp [h.up.ne',h.qp.ne',(add_pos h.tp h.bpo).ne']
  rw [mul_one_sub,h₂]
  unfold cut
  linarith only [h.total,mul_le_mul_of_nonneg_right h₁ h.Bp]
theorem joint {x : ℝ} (hx : 0.954 ≤ x) (hk : x*mass q t u < κ) :
    funds q t u b A B < 1-x-3.816*(eps q t b)^2 := by
  have h₁ := hk.trans_le h.both
  rw [mul_one_sub] at h₁
  have h₃ : funds q t u b A B < 1-x := by
    apply lt_of_mul_lt_mul_left _ h.cut_pos.le
    linarith only [h₁,mul_le_mul_of_nonneg_left h.cut_le (by linarith only [hx] : 0 ≤ x)]
  have h₄ := mul_le_mul_of_nonneg_left (show 0.954 ≤ 1-funds q t u b A B by
    linarith only [h₃,hx]) (sq_nonneg (eps q t b))
  have h₅ := hk.trans_le h.both
  rw [h.cut_eq] at h₅
  apply lt_of_mul_lt_mul_left _ h.mass_pos.le
  linarith only [h₅,mul_le_mul_of_nonneg_left h₄ h.mass_pos.le]

end BandData
end Colouring.Sharp
