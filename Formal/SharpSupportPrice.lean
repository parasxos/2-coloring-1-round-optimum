module

public import SharpSupportSound
public import SharpEulerPrice

@[expose] public section


/-! W02. The coefficient of the area error is at least twice the
height plus the normalized gap. The comparison remains strict at
either limiting height. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
variable {Z H I J T U : Box} {z h i j t r : ℝ}

lemma C_floor (hh:0.068 ≤ h) (hz:0<z) (hu:z ≤ 0.096) : 0.13*z < C z h := by
  unfold C Euler.C
  linarith only [mul_nonneg (sub_nonneg.mpr hh)
    (show 0≤h+0.068+z by linarith only [hh,hz]),sq_nonneg (z-0.096),hu]

lemma basic_disc {c x:ℝ} (hc:0.068≤c) (hx:0≤x) (hu:x≤1) :
    x*(1-x)^2 ≤ 0.52*(x+c) := by
  rcases le_total 0.3 x with h|h
  · have he := pow_le_pow_left₀ (sub_nonneg.mpr hu)
      (show 1-x ≤ 0.7 by linarith only [h]) 2
    linarith only [mul_le_mul_of_nonneg_left he hx,hc,hx]
  have hw : (1-x)^2 ≤ 1-1.7*x := by linarith only [mul_nonneg hx (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left hw hx,sq_nonneg (1.7*x-0.24),hc]

lemma root_disc (hh:0.068≤h) (hz:0<z) (hu:z≤0.096) (hj:0<j)
    (hc:(h+z)*j ≤ z) :
    (z-(h+z)*j)^2*j ≤ 4*z*C z h*(j+z) := by
  have hp : 0<h+z := by linarith only [hh,hz]
  have hd := basic_disc (c:=h+z) (x:=(h+z)*j/z)
    (by linarith only [hh,hz]) (by positivity) ((div_le_iff₀ hz).mpr (by simpa using hc))
  field_simp at hd
  have hd' : (z-(h+z)*j)^2*j ≤ 0.52*z^2*(j+z) := by
    linarith only [hd]
  refine hd'.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (C_floor hh hz hu).le (show 0≤z*(j+z) by positivity)]

lemma price_lower (hh:0.068≤h) (hz:0<z) (hu:z≤0.096) (hj:0<j) (hi:0 < i) :
    2*h+z ≤ Euler.D z h 0.16 i j := by
  have hh' : 0<h := by linarith only [hh]
  have hc : 0 < C z h := by unfold C Euler.C;positivity
  rw [Euler.D]
  rcases le_total (z*(1-i-j)-h*j) 0 with hw|hw
  · rw [max_eq_right hw,zero_div,sub_zero]
    exact le_add_of_nonneg_right (div_nonneg hc.le (by positivity))
  rw [max_eq_left hw]
  have hd := root_disc hh hz hu hj (by linarith only [hw,mul_pos hz hi])
  have he : 0 ≤ z*j*i^2-(z-(h+z)*j)*j*i+C z h*(j+z) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hz hj)
    linarith only [mul_le_mul_of_nonneg_right hd hj.le,sq_nonneg (2*z*j*i-(z-(h+z)*j)*j)]
  change 2*h+z ≤ 2*h+z+C z h/(i*j)-_
  field_simp
  linarith only [he]

lemma raw_price {u α β : ℝ} (hp:0<u)
    (hh:0.068 ≤ h/u) (hz:0<z/u) (hu:z/u ≤ 0.096)
    (hj:h+z<β) (hi:h<α) :
    2*h+z ≤ Euler.rawD u z h α β 0.16 := by
  have hh' : 0 < h := by linarith only [(le_div_iff₀ hp).mp hh,hp]
  have hz' : 0 < z := (div_pos_iff_of_pos_right hp).mp hz
  have hc : 0<β-h-z := by linarith only [hj]
  have hi := sub_pos.mpr hi
  have hb : 0<β-h := by linarith only [hc,hz']
  have hn : z/u*(1-(α-h)/u-(β-h-z)/u)-h/u*((β-h-z)/u) =
      (z*Euler.rawK u z h α β-h*(β-h-z))/u^2 := by unfold Euler.rawK;field_simp;ring
  have he : max ((z*Euler.rawK u z h α β-h*(β-h-z))/u^2) 0 =
      max (z*Euler.rawK u z h α β-h*(β-h-z)) 0/u^2 := by
    rcases le_total 0 (z*Euler.rawK u z h α β-h*(β-h-z)) with ht|ht
    · rw [max_eq_left ht,max_eq_left (div_nonneg ht (sq_nonneg u))]
    rw [max_eq_right ht,max_eq_right (div_nonpos_of_nonpos_of_nonneg ht (sq_nonneg u)),zero_div]
  have hl := price_lower hh hz hu (div_pos hc hp) (div_pos hi hp)
  have hw : Euler.rawD u z h α β 0.16 =
      u*Euler.D (z/u) (h/u) 0.16 ((α-h)/u) ((β-h-z)/u) := by
    rw [Euler.rawD,Euler.raw_width hp,Euler.D,hn,he,show (β-h-z)/u+z/u=(β-h)/u by field_simp;ring]
    unfold Euler.W Euler.C Euler.rawK
    field_simp
    ring
  rw [hw]
  exact le_trans (le_of_eq (show 2*h+z=u*(2*(h/u)+z/u) by field_simp)) (mul_le_mul_of_nonneg_left hl hp.le)

#print axioms raw_price
end Colouring.Continuum.Residual.Support
