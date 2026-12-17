module

public import SharpMatchPlane

@[expose] public section


/-! K04. Combine the two endpoints by the exact weighted square,
with a separate small-correction estimate for a single short strip. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match
open Colouring.Matching
variable {N z h e κ H i j A B K D Q f x b :ℝ}

lemma charge_nn (hk:0<K) (hu:K≤0.625) (hh:0≤H) (hq:8*Tree.gammaT≤Q) :
    0 ≤ charge K H Q := by
  refine le_trans ?_ (charge_lower hk (by linarith only [hu]) hh hq)
  have he:=pow_le_pow_left₀ hk.le hu 2
  have h₁:0≤1-K^2:=by linarith only [he]
  have h₂:0≤3-2*Tree.r*K-K^2:=by
    linarith only [he,hu,mul_le_mul_of_nonneg_right
      (show Tree.r≤0.323 by linarith only [Tree.r_bounds.2]) hk.le]
  positivity

lemma weighted_square {a v d y:ℝ} :
    (a+v)*(a*y^2+v*(y-d)^2)=a*v*d^2+((a+v)*y-v*d)^2 := by ring

lemma endpoint_payment {a v m C:ℝ} (hd:0<D) (hu:D≤0.23) (ha:0<a) (hv:0<v)
    (hc:0≤C)
    (hp:0<0.23^2*(a*v-(a+v)*m)+32*(a+v)*C) :
    m*D^2 < 32*C+a*z^2+v*(z-D)^2 := by
  have he:=mul_pos hp (pow_pos hd 2)
  have h₀:=mul_nonneg (mul_nonneg (add_pos ha hv).le hc)
    (sub_nonneg.mpr (pow_le_pow_left₀ hd.le hu 2))
  apply lt_of_mul_lt_mul_left _ (add_pos ha hv).le
  linarith only [he,h₀,weighted_square (a:=a) (v:=v) (y:=z) (d:=D),sq_nonneg ((a+v)*z-v*D)]

lemma first_one (hk:0.29≤K) (hz:0≤z) (hd:D≤0.23) :
    (loA K+loV K z)*(4*K/3*D)<loA K*loV K z := by
  have hp : 0<K:=by linarith only [hk]
  have ha:1.2*K ≤ loA K := by
    unfold loA;linarith only [sq_nonneg (K-0.3)]
  have hv:0.5*K ≤ loV K z := by
    unfold loV;linarith only [hk,mul_nonneg hp.le hz]
  have he:=mul_le_mul (show 0.89*K≤loA K-0.31*K by linarith only [ha])
    (show 0.19*K≤loV K z-0.31*K by linarith only [hv]) (by positivity)
    (by linarith only [hp,ha])
  have hh : 4*K/3*D ≤ 0.31*K :=
    by linarith only [hp,mul_le_mul_of_nonneg_left hd hp.le]
  linarith only [he,pow_pos hp 2,mul_le_mul_of_nonneg_left hh
    (show 0≤loA K+loV K z by linarith only [ha,hv,hp])]

theorem positive (hk:0.29≤K) (hu:K≤0.625) (hh:0.104≤H) (hl:H≤0.1266)
    (hz:0≤z) (ht:z≤0.068) (hd:0<D) (hd':D≤0.23)
    (hn:3.90≤N) (hn':N≤3.94) (hq:8*Tree.gammaT≤Q) :
    (4*K/3)*max (K*N-(1-z)) D*D^2 < 32*P₀ K D H z N (charge K H Q) := by
  have hp:0<K:=by linarith only [hk]
  have ha:0<loA K:=by unfold loA; positivity
  have hv:0<loV K z:=by unfold loV; linarith only [hk,mul_nonneg hp.le hz]
  have he:0<H:=by linarith only [hh]
  have hc:=charge_nn hp hu he.le hq
  have ha' : loA K≤N-3-2*H+2*K^2+4*z*K/3 := by
    unfold loA
    linarith only [hn,hl,mul_nonneg hz hp.le]
  have hv' : loV K z≤8*H*(K-H)+4*K*z+2*z^2 := by
    unfold loV
    linarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0≤K-H-0.104 by linarith only [hl,hk]),sq_nonneg z]
  refine lt_of_lt_of_le (b:=32*charge K H Q+loA K*z^2+loV K z*(z-D)^2) ?_ ?_
  · refine endpoint_payment hd hd' ha hv hc ?_
    rcases le_total (K*N-(1-z)) D with h|h
    · rw [max_eq_right h]
      exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr (first_one hk hz hd')))
        (mul_nonneg (by positivity) hc)
    rw [max_eq_left h]
    have hm:=margin_pos hk hu hz ht
    unfold margin at hm
    have hh':=(add_pos ha hv).le
    have hb:4*K/3*(K*N-(1-z))≤4*K/3*(3.94*K-1+z) := by
      exact mul_le_mul_of_nonneg_left
        (by linarith only [mul_le_mul_of_nonneg_left hn' hp.le]) (by positivity)
    linarith only [hm,mul_le_mul_of_nonneg_left hb hh',
      mul_le_mul_of_nonneg_left (root_plane hk hu he.le hq) hh']
  unfold P₀
  linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg z),
    mul_le_mul_of_nonneg_right hv' (sq_nonneg (z-D))]

#print axioms positive
end Colouring.Continuum.Residual.Localize.Match
