module

public import SharpMatchMargin

@[expose] public section


/-! W17. The two polynomial comparisons in central-length units.
The projection cost is paid from the observed area, without discarding
the second area coefficient. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match
open Colouring.Matching
variable {N z h e κ H i j A B K D Q f x b :ℝ}

def endBound (k f j A b κ F:ℝ) :=
  let p:=k-f
  let v:=k-j
  let w:=k-2*f
  let D:=j-f
  (3+κ)/8*w^4+f*(k^2*p+f*j*v-f*A+p^3)+w*f*(p-b)*(w+b)+
    f*(b-f)*(D*(v+b-f)-A+F)

lemma end_eq (k f j A b κ F:ℝ) :
    let K:=k-f-j
    let D:=j-f
    base k K-endBound k f j A b κ F =
      -K^4/24-κ*(K+D)^4/8+K*D^3/24+K*f^3/12+
      K*f*(b-j/2)^2 + f*b*A-f*(b-f)*F := by
  dsimp only
  unfold base endBound
  dsimp only
  ring

lemma area_paid (hf:0<f) (hb:f≤b) (hc:0≤h) (hz:0≤z)
    (hx:0≤x) (ha:(j-b)*x≤A) (hm:b-f≤j-b) :
    f*(b-f)*(x*(f+(h+z)+z*(h+z)/f+b-f)) ≤ ((h+z)*(f+z)+f*b)*A := by
  have hw : (b-f)*x ≤ A := le_trans (mul_le_mul_of_nonneg_right hm hx) ha
  have hv:=mul_le_mul_of_nonneg_left hw
    (show 0≤(h+z)*(f+z)+f*b by have := hf.trans_le hb;positivity)
  field_simp
  linarith only [hv]

set_option maxHeartbeats 600000 in
lemma above (hp:0<K) (hu:K≤0.58) (hv:2*H≤K) (hl:0.104≤H) (hh:H≤0.127)
    (hz:0≤z) (hn:3.90≤N) (hq:8*Tree.gammaT≤Q) (hm:Cubic.Q₀≤Q)
    (hd:0≤D) (he:D≤K) (hk:κ≤0.03545)
    (hf:0.702-K≤2*f) :
    K^4/24 + κ*(K+D)^4/8 - K*D^3/24 < Q*K^4 + P₀ K D H z N (charge K H Q) + K*f^3/12 := by
  linarith only [harm_scaled hp hd he hk hm,p0_lower hp hu hv hl hh hz hn D Q,
    root_margin hp hu (by linarith only [hl]) hq hf]

set_option maxHeartbeats 900000 in
theorem step (a:Given N z h e κ H i j A B) (hq:8*Tree.gammaT≤Q)
    (hb:i-z≤b) (ha:(j-b)*x≤A) (hx:0≤x) (hm:0.12<j-b) :
    endBound (1-z) (i-z) j A b κ (x*(i+h+z*(h+z)/(i-z)+b-(i-z))) <
      floor (1-i-j) (j+z-i) H z N Q A i := by
  have hf:0< i-z:=by linarith only [a.fmin]
  have hk:0<1-i-j:=by linarith only [a.kmin]
  have he:=a.joint_data
  have hc:=above (H:=H) (D:=j+z-i) (κ:=κ) (f:=i-z) hk (by linarith only [hb,hm,a.left_bound,a.capH,a.midpoint])
    (by linarith only [a.sum]) (by linarith only [he.hl,a.zp]) (by linarith only [a.capH])
    a.zp.le a.Nlo.le hq
  have hs:=hc (by linarith only [hq,gamma_bounds.1,show Cubic.Q₀=8*0.006019297417 from rfl])
    (by linarith only [hm,hb]) (by linarith only [a.kmin,a.difference_upper])
    a.kappa (by linarith only [a.difference_upper,a.narrow])
  have hg:=area_paid hf hb a.hp.le a.zp.le hx ha
    (by linarith only [a.difference_upper,hm])
  rw [show i-z+(h+z)=i+h by ring,sub_add_cancel] at hg
  have hv:=end_eq (1-z) (i-z) j A b κ (x*(i+h+z*(h+z)/(i-z)+b-(i-z)))
  dsimp only at hv
  rw [show 1-z-(i-z)-j=1-i-j by ring,show j-(i-z)=j+z-i by ring] at hv
  unfold floor
  rw [show H+z/2=h+z by linarith only [a.midpoint]]
  linarith only [hs,hv,hg,mul_nonneg (mul_nonneg hk.le hf.le) (sq_nonneg (b-j/2))]

#print axioms step
end Colouring.Continuum.Residual.Localize.Match
