module

public import SharpSpikeCoarse

@[expose] public section


/-! A05. Divide the crossing comparison by the square of the positive
distance from t to the best binary rank. The coarse stage gives t>1/3,
so the third term vanishes and A/x≤F/t. -/

noncomputable section
namespace Colouring.Sharp

def spikeF (t v : ℝ) := 2*(v^2+v*t+t^2)-(v+t)
def spikeCurv (t : ℝ) :=
  let k := 1-2*t
  2*(1/4-(k+2*0.256)/4+0.068*(k^2+2*k*0.254+3*0.254^2))
def spikeDen (t b u D R : ℝ) :=
  t^2-(max ((t+b)*u-(t-b)*(0.4*t)) 0+(t+b)*D)*R

def spikeCost (t q u D g j d A B : ℝ) :=
  (1+q/u+D/t)*A*B+(j*q^2/u+q*D/t)*g*d*B+
  (q^2/2+(1-2*t)^2/128+D^2)*(g*d)^2+g*(1-g)*d^2*q*t

structure Fine (t g j v q u D b R d A B : ℝ) : Prop where
  tl : 1/3 < t
  th : t < v
  vl : 0.37230 < v
  vh : v < 0.37269
  gl : 0 ≤ g
  gh : g ≤ 1
  jl : 0 ≤ j
  jh : j ≤ 1
  test : R < g → j = 0
  um : 0.254 < u
  ut : u = 1-2*t-D
  qt : q = t+D
  qm : q < 0.38
  dl : 0.003 < D
  dh : D < 0.02
  dx : D ≤ 2*(v-t)
  bp : 0 < b
  b0 : b ≤ (1-t)*0.008/u
  br : b ≤ (1-t)*R*D/u
  rl : 0 ≤ R
  rh : R < 1/2
  rv : R ≤ 4*(3*(t+b)-1)*u*q*(1-g*(1-j))/(t-b)^2
  dp : 0 < d
  dd : D = d*(v-t)
  dn : d*spikeDen t b u D R ≤ spikeF t v
  ap : 0 ≤ A
  ah : A ≤ spikeF t v/t
  Bp : 0 ≤ B
  Bh : B ≤ t*d*R
  cost : spikeCurv t*(max (1-g*d) 0)^2 ≤ spikeCost t q u D g j d A B

namespace Spike
variable {t b w z u A B C D L V : ℝ} (h : Spike t b w z u A B C D L V)
include h

theorem b_small : b ≤ 0.16*(3*w-1) := by
  apply le_of_mul_le_mul_left _ h.up
  linarith only [h.failB,mul_le_mul_of_nonneg_right h.tp.le h.vp,h.V_small,mul_pos h.gp h.up]

theorem w_bound : w*u ≤ t^2 := by
  have he : w+u ≤ 2*t := by linarith only [h.b_small,h.total,h.wt,h.budget.gap,h.gp]
  linarith only [sq_nonneg (w-u),mul_le_mul_of_nonneg_right he
    (add_pos h.wp h.up).le,mul_le_mul_of_nonneg_right he (show 0 ≤ t by linarith only [h.tp])]

variable {v E : ℝ}

theorem first_error (hb : v^2*(1-2*v) ≤ w*z*u-w*A-(z-L)*B) :
    t^2*D + w*A + (z-L)*B + u*b^2 ≤ spikeF t v*(v-t)+w*u*D := by
  have h₀ : w*z=t^2+w*D-b^2 := by rw [h.wt,h.zt];ring
  unfold spikeF
  linarith only [hb,congrArg (·*u) h₀,congrArg (t^2*·) h.total]

theorem area_fine (hb : v^2*(1-2*v) ≤ w*z*u-w*A-(z-L)*B) :
    A*t ≤ spikeF t v*(v-t) := by
  have hz : L ≤ z := by linarith only [h.length_cap,h.zp]
  linarith only [h.first_error hb,mul_le_mul_of_nonneg_right h.w_bound h.budget.gap.le,
    mul_nonneg (sub_nonneg.mpr hz) h.Bp,mul_nonneg h.up.le (sq_nonneg b),
    mul_le_mul_of_nonneg_right (show t ≤ w by linarith only [h.wt,h.bp]) h.Ap]

theorem den_fine (hb : v^2*(1-2*v) ≤ w*z*u-w*A-(z-L)*B)
    (hE : 0 ≤ E) (hev : E ≤ V) (heB : 0.4*t*E ≤ B) (he : u*D-u*E-D*V ≤ A) :
    D*spikeDen t b u D (V/D) ≤ spikeF t v*(v-t) := by
  have hc : (t-b)*(0.4*t)*E ≤ (z-L)*B := by
    have hl : t-b ≤ z-L := by linarith only [h.zt,h.budget.band]
    have ht : 0 < t := by linarith only [h.tp]
    rw [mul_assoc]
    exact mul_le_mul hl heB (by positivity) (by linarith only [h.length_cap,h.zp])
  have hg : (w*u-(t-b)*(0.4*t))*E ≤ max (w*u-(t-b)*(0.4*t)) 0 * V :=
    mul_le_mul (le_max_left _ _) hev hE (le_max_right _ _)
  rw [spikeDen,← h.wt,mul_sub,← mul_assoc D _ (V/D),mul_comm D (_ + _),mul_assoc,
    mul_div_cancel₀ _ h.budget.gap.ne']
  linarith only [h.first_error hb,hc,hg,mul_le_mul_of_nonneg_left he h.wp.le,
    mul_nonneg h.up.le (sq_nonneg b)]

theorem rate_fine {g j : ℝ} (hl : L ≤ D*(1-g*(1-j))) :
    V/D ≤ 4*(3*(t+b)-1)*u*(t+D)*(1-g*(1-j))/(t-b)^2 := by
  have ht : b < t := by linarith only [h.b_small,h.budget.whi,h.tp]
  have hx : t-b ≤ z-L := by linarith only [h.zt,h.budget.band]
  have hu : 0 < z-L := lt_of_lt_of_le (sub_pos.mpr ht) hx
  have hc : C ≤ (3*w-1)*u*(t+D) := h.budget.cost.trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [h.zt,h.bp]) (mul_pos h.gp h.up).le)
  have hn := mul_le_mul hc hl h.budget.length
    (mul_pos (mul_pos h.gp h.up) (add_pos (lt_trans (by norm_num) h.tp) h.budget.gap)).le
  rw [← h.wt,div_le_div_iff₀ h.budget.gap (sq_pos_of_pos (sub_pos.mpr ht))]
  linarith only [hn,(le_div_iff₀ (sq_pos_of_pos hu)).mp h.vm,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.le) hx 2) h.vp]

#print axioms den_fine
#print axioms rate_fine
end Spike
end Colouring.Sharp
