module

public import StrictMatchingShell

@[expose] public section

/-!
Scalar normalization and weighting for the large-gap branch of K06.
All inputs are explicit. In particular neither an active-pair test nor
stationarity of the deleted restriction is assumed.
-/
namespace Colouring.Matching
noncomputable section

def Q₀ : ℝ := 8*0.006019297417
def κ₀ : ℝ := 0.03545

theorem domain {K D H z q A : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.068)
    (hk : 0.235 < K) (hd : 0.30*K ≤ D) (hd' : D ≤ 0.23) (hq : q ≤ 0.56)
    (ha : A ≤ 0.011) (he : K-D = 1+2*H-2*q)
    (hdel : 4*Q₀-1/6-H/4+0.084^3/12+z*(0.040625-9*z/64) ≤ 0) :
    0.104 < H ∧ D/K < 0.725 ∧ A/K^2 < D/K*(1-D/K) := by
  unfold Q₀ at hdel
  have hh : 0.104 < H := by
    linarith [mul_nonneg hz (show 0 ≤ 0.040625-9*z/64 by linarith)]
  have hp : 0 < K := by linarith
  have bk : 0.088 < K-D := by linarith
  refine ⟨hh,(div_lt_iff₀ hp).mpr (by linarith),?_⟩
  rw [show D/K*(1-D/K) = D*(K-D)/K^2 by field_simp]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < K^2)).mpr
  rcases le_total D (0.60*K) with h|h
  · linarith only [ha,mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 0.70*K-D by linarith),
      mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 0.235) hk]
  · have le : 0.60*0.235 < D := by linarith
    linarith only [ha,mul_lt_mul_of_pos_left bk (by linarith : 0 < D),le]

def T₀ (p d : ℝ) := (p-1-d)/2
def W (p d H : ℝ) := (T₀ p d)^2/2 + H*p*T₀ p d
def R (p d : ℝ) := 1.47^2/2-d*(0.932*p-1)/4+d^2/8
def B (d : ℝ) := 1/24+κ₀*(1+d)^4/8-d^3/24-Q₀
def V (p H : ℝ) := 8*(H*p)*(1-H*p)
def A (p H : ℝ) := (0.9-2*H)*p^2+2
def quad (p d H y : ℝ) := A p H*y^2+(V p H+4*d*y)*(1-y)^2
def F (p ρ : ℝ) := (p^2-1)*(1-ρ*p)^2*(3-2*ρ/p-1/p^2)/48

/-- Shifted area term on the deleted restriction. -/
theorem area {p d y H T : ℝ} (ht : T = T₀ p d-d*y/2)
    (hu : 0 ≤ H*p) (hdy : 0 ≤ d*y) :
    W p d H ≤ T^2/2 + (H*p+d*y/2)*(T+d*y) := by
  rw [ht]
  unfold W
  linarith only [mul_nonneg hu hdy,sq_nonneg (d*y)]

/-- Matching (6), moving the area term to the same side as the shell term.
X is x/K and b is the new strip width divided by K. -/
theorem match_weight {p d y H T X b N : ℝ}
    (ht : T = T₀ p d-d*y/2) (hu : 0 ≤ H*p) (hd : 0 ≤ d)
    (hdy : 0 ≤ d*y) (hz : d*y ≤ 0.068*p) (hx : 0 ≤ X)
    (he : X = (N-p+d*y)/2) (hb : b ≤ d) (hn : 1 ≤ N) (hn' : N ≤ 3.94) :
    W p d H - R p d ≤ (H*p+d*y/2)*(T+d*y) - (X*T+X^2/2+X*b/2) := by
  have h := area ht hu hdy
  have eq : X*T+X^2/2+X*d/2+T^2/2 = (N-1)^2/8-d*T/2-d^2/8 := by
    rw [he,ht]; unfold T₀; ring
  have hT : (0.932*p-1-d)/2 ≤ T := by unfold T₀ at ht; linarith
  unfold R
  linarith only [h,eq,mul_le_mul_of_nonneg_left hb hx,mul_le_mul_of_nonneg_left hT hd,
    mul_self_le_mul_self (sub_nonneg.mpr hn) (show N-1 ≤ 2.94 by linarith)]

structure Inputs (p d H r y ρ : ℝ) : Prop where
  pl : 1.45 ≤ p
  dl : 0.30 ≤ d
  du : d ≤ 0.725
  dp : d ≤ 0.23*p
  hl : 0.104 ≤ H
  hu : H ≤ 0.159
  up : H*p ≤ 1/2
  rl : 0 ≤ r
  ru : r ≤ 0.011*p^2
  yl : 0 ≤ y
  yu : y ≤ 5/9
  xl : 0.32218 ≤ ρ
  xu : ρ ≤ 0.32219

def Shell (p d H r y ρ : ℝ) :=
  F p ρ + d^2 * quad p d H y / 32 - B d + r*(W p d H-C d)
def Other (p d H r y ρ : ℝ) :=
  F p ρ + d^2 * quad p d H y / 32 - d^2*(3.94-p+d*y)/24 + r*(W p d H-R p d)

/-- The polynomial before minimization in the common comparison. -/
def poly (p H y δ w : ℝ) :=
  (A p H+V p H-8*δ)*y^2-2*(V p H-2*δ*(1-w/3))*y + V p H - 4*w*(3.94-p)/3

theorem weight_change {p d H y δ w : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ d)
    (hy : 0 ≤ y) (hy' : y ≤ 5/9) (hw : w ≤ 2/5) :
    poly p H y δ w ≤ quad p d H y - 4*w*(3.94-p+d*y)/3 := by
  have ht : 0 ≤ (1-y)^2-w/3 := by nlinarith
  unfold poly quad
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) hy) ht,
    mul_nonneg hδ (pow_nonneg hy 3)]

theorem blended {p d H r y ρ δ w : ℝ} (h : Inputs p d H r y ρ)
    (hδ : 0 ≤ δ) (hd : δ ≤ d) (hw : w ≤ 2/5) :
    F p ρ + d^2*poly p H y δ w/32 - (1-w)*B d +
      r*(W p d H-(1-w)*C d-w*R p d) ≤
    (1-w)*Shell p d H r y ρ + w*Other p d H r y ρ := by
  have e := mul_le_mul_of_nonneg_left (weight_change (p := p) (H := H) hδ hd h.yl h.yu hw) (sq_nonneg d)
  unfold Shell Other
  linarith only [e]

#print axioms domain
#print axioms match_weight
#print axioms blended
end
end Colouring.Matching
