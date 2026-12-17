module

public import Mathlib

@[expose] public section


/-! R11. All lengths are in units of u. The numerator of
the displacement r is used so that no ratio is needed at z=0. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic

def Q₀ : ℝ := 8*0.006019297417
def Q (N z e:ℝ) := (8-N*(N-3)^2-12*N*(e-z/2)^2)/96
def B (N:ℝ) := (N-1)^2*(4-N)/24
def base (H:ℝ) := (1+6*H^2+4*H^3+H^4)/24
def D (N z H:ℝ) := ((1+H)*(N-z)-1-2*H^2)/6
def G (N z e κ H:ℝ) :=
  Q N z e-κ*(1+H+z)^4/8-base H+H*B N+
  z^2*(((1+H)*N-1)/32-H*(1+H)/16+z*(1+H)/96)+
  H*z*(e-3*z/4)/4+D N z H*(e-3*z/4)^2

structure Inputs (N z e κ h : ℝ) (n:ℕ) : Prop where
  nmin : 3≤n
  depth : (n:ℝ)*e=(N-1-z)/2-h
  lower : 3*((n:ℝ)-1)*z ≤ 2*(2*(n:ℝ)-1)*e
  upper : 2*(2*(n:ℝ)+1)*e ≤ 3*((n:ℝ)+1)*z
  lo : 2.38 ≤ N
  hi : N ≤ 3.94
  zp : 0 < z
  zcap : z ≤ 1/3
  ep : 0 < e
  hp : 0 < h
  kp : 0 < κ
  kappa : κ*N^3=(N-1)^2/4-(e-z/2)^2
  floor : Q₀ ≤ Q N z e
  interval : G N z e κ h ≤ 0
  cube : 27*(h*(h+z)+e*(z-e)) ≤ (1-2*h-z)^3

variable {N z e κ h H : ℝ} {n : ℕ}

lemma B_id (N z e:ℝ) : B N = 4*Q N z e-1/6+N*(e-z/2)^2/2 := by
  unfold B Q;ring

namespace Inputs
variable (a:Inputs N z e κ h n)
include a

lemma e_floor : 0.6*z ≤ e := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast a.nmin
  apply le_of_mul_le_mul_left _ (show 0<2*(2*(n:ℝ)-1) by linarith only [hn])
  linarith only [a.lower,mul_nonneg (sub_nonneg.mpr hn) a.zp.le]

lemma e_cap {k:ℕ} (hk : k≤n) :
    e ≤ (3*((k:ℝ)+1)/(2*(2*(k:ℝ)+1)))*z := by
  have hn : (k:ℝ)≤n := by exact_mod_cast hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*(2*(n:ℝ)+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_left a.upper (show 0≤2*(2*(k:ℝ)+1) by positivity),
    mul_nonneg (sub_nonneg.mpr hn) a.zp.le]

lemma charge {c s:ℝ} (hc : e≤c*z) (hs : s≤c*(1-c)) : s*z^2 ≤ e*(z-e) := by
  have h₀ : z ≤ e+c*z := by linarith only [a.e_floor,hc,a.zp]
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

lemma cap : e ≤ 6/7*z := by
  have hh := a.e_cap a.nmin
  norm_num at hh
  linarith only [hh]

lemma count {k:ℕ} {u:ℝ} (hu : e≤u) (hu' : ((k:ℝ)-1)*u < (N-1-z)/2-h) : k≤n := by
  by_contra! h
  have hn : (n:ℝ)+1 ≤ k := by exact_mod_cast h
  linarith only [a.depth,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),
    mul_nonneg (sub_nonneg.mpr hn) (a.ep.le.trans hu),hu']

lemma shell {s u v:ℝ} (hs : s*z^2 ≤ e*(z-e)) (hs₀:0 ≤ s) (hu : 0≤u) (hv : 0≤v)
    (he : (1-2*u-v)^3 < 27*(u*(u+v)+s*v^2)) :
    h<u ∨ z<v := by
  by_contra! h₁
  have hz : 0 ≤ 1-2*h-z := by
    by_contra! h₀
    linarith only [a.cube,show 0 ≤ s*z^2 by positivity,hs,
      mul_pos a.hp (add_pos a.hp a.zp),mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-2*h-z)) h₀.le]
  have hw := pow_le_pow_left₀ hz (show 1-2*h-z≤1-2*u-v by linarith only [h₁.1,h₁.2]) 3
  have ht := mul_le_mul h₁.1 (add_le_add h₁.1 h₁.2) (add_nonneg hu hv) a.hp.le
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h₁.2 2) hs₀
  linarith only [a.cube,hs,hw,ht,hm,he]

end Inputs
end Colouring.Continuum.Residual.Cubic
