module

public import SharpJointForward

@[expose] public section


/-! W16, reversed orientation. Lower bound the central term at
fixed q+t, then recover a multiple of the entire shell budget. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted

def back (q t k H T:ℝ) :=
  t*(1-q)+0.4*t*(1-t)+1.56*H*t+(q+t)*k-4.76*H-3.48*H^2-0.0588+0.89*T^2

variable {k H q t T z W:ℝ}

lemma at_left (hk:0.29≤k) (hu:k≤0.625) (hp:0.104≤H) (hh:H≤0.1266)
    (ht:0.35≤t) (ho:q-t≤0.045) (hs:q+t=1+2*H-k) (hm:0.5+H/2-t≤T) :
    0.269+0.991*k-1.35*k^2-(4.42-2.62*k)*H+0.89*(k/2-0.041)^2 ≤ back q t k H T := by
  let t₀:=0.4775+H-k/2
  let m:=k/2-0.041
  have he: t₀≤t := by unfold t₀;linarith only [ho,hs]
  have hl: 0≤ m := by unfold m;linarith only [hk]
  have hm':m-(t-t₀)≤T := by unfold m t₀;linarith only [hm,hh]
  have hv : 0 ≤ 0.4-0.44*H+k+0.6*(t+t₀)-1.78*m := by
    unfold m t₀
    linarith only [hk,hu,ht,hp,hh]
  have hw:=mul_nonneg hv (sub_nonneg.mpr he)
  have hc:=mul_le_mul_of_nonneg_left hm' hl
  have hs':=sq_nonneg (T-m)
  unfold m t₀ at hw hc
  unfold m at hs'
  unfold back
  linarith only [hs,mul_le_mul_of_nonneg_right hh (show 0≤H by linarith only [hp]),
    congrArg (· * t) hs,congrArg (· * k) hs,hp,hw,hc,hs']

lemma rebate (hk:0.29≤k) (hu:k≤0.625) (hp:0.104≤H) (hh:H≤0.1266)
    (hm:W≤(P k-H)*(H+(1-k)/2)+0.072*z^2) (hw:0≤W) (hz:0≤z) (hz':z≤0.068) :
    7.5*W ≤ (4.42-2.62*k)*(P k+0.0012-H) := by
  have ha:0.291 ≤ H+(1-k)/2 := by linarith only [hp,hu]
  have he : W ≤ (P k+0.0012-H)*(H+(1-k)/2) := by
    linarith only [hm,pow_le_pow_left₀ hz hz' 2,ha]
  have hb:=nonneg_of_mul_nonneg_left (hw.trans he) (show 0<H+(1-k)/2 by linarith only [ha])
  have hc : 7.5*(H+(1-k)/2) ≤ 4.42-2.62*k := by linarith only [hh,hk]
  linarith only [he,mul_le_mul_of_nonneg_left hc hb]

lemma cubic_floor (_hk:0.29≤k) (hu:k≤0.625) :
    0.062 < 0.269+0.991*k-1.35*k^2-(4.42-2.62*k)*(P k+0.0012)+0.89*(k/2-0.041)^2 := by
  have hm:0≤0.8991-1.31*(k-0.38) := by linarith only [hu]
  unfold P
  linarith only [hu,mul_nonneg hm (sq_nonneg (k-0.38))]

lemma baseline_back (hk:0.29≤k) (hu:k≤0.625) (hp:0.104≤H) (hh:H≤0.1266)
    (ht:0.35≤t) (ho:q-t≤0.045) (hs:q+t=1+2*H-k) (hm:0.5+H/2-t≤T)
    (he:W≤(P k-H)*(H+(1-k)/2)+0.072*z^2) (hw:0≤W) (hz:0≤z) (hz':z≤0.068) :
    0.062+7.5*W < back q t k H T := by
  linarith only [at_left hk hu hp hh ht ho hs hm,rebate hk hu hp hh he hw hz hz',cubic_floor hk hu]

#print axioms baseline_back
end Colouring.Continuum.Residual.Localize.Joint
