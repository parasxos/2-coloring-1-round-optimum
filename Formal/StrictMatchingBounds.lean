module

public import StrictMatchingWeight

@[expose] public section

/-!
Scalar bounds for K06, alt-matching sections 2–5.
The polynomial G is bounded before taking the infimum in y.
-/
namespace Colouring.Matching
noncomputable section

variable {p d H r y ρ : ℝ}

set_option maxHeartbeats 800000 in
theorem bBounds (h : Inputs p d H r y ρ) :
    B d ≤ 0.05625*d^2 ∧
    (0.36 ≤ d → B d ≤ 0.0525*d^2) ∧
    (0.42 ≤ d → B d ≤ 0.048*d^2) ∧
    (0.50 ≤ d → B d ≤ 0.043*d^2) := by
  have aux (s : ℝ) (hs : s ≤ d) :
      0 ≤ d-s ∧ 0 ≤ (d-s)^3 ∧ 0 ≤ (d-s)^3*(0.725-d) := by
    have e := sub_nonneg.mpr hs
    exact ⟨e, pow_nonneg e 3, mul_nonneg (pow_nonneg e 3) (sub_nonneg.mpr h.du)⟩
  unfold B κ₀ Q₀
  refine ⟨?_,fun h' => ?_,fun h' => ?_,fun h' => ?_⟩
  · obtain ⟨a,b,c⟩ := aux _ h.dl
    linarith only [a,b,c,sq_nonneg (d-0.30)]
  · obtain ⟨a,b,c⟩ := aux _ h'
    linarith only [a,b,c,sq_nonneg (d-0.36)]
  · obtain ⟨a,b,c⟩ := aux _ h'
    linarith only [a,b,c,sq_nonneg (d-0.42)]
  · obtain ⟨a,b,c⟩ := aux _ h'
    linarith only [a,b,c,sq_nonneg (d-0.50)]

theorem cBound (h : Inputs p d H r y ρ) : C d ≤ 0.22 := by
  have hd : 0 < d := by linarith [h.dl]
  have e : L d ≤ 0.2 := (div_le_iff₀ (by positivity : 0 < 2+4*d)).mpr (by linarith [h.du])
  unfold C
  linarith only [e,mul_self_le_mul_self (show 0 ≤ L d by unfold L; positivity) e]

theorem wBound (h : Inputs p d H r y ρ) {s w : ℝ} (hs : 1.45 ≤ s) (hp : s ≤ p)
    (hw : w ≤ ((0.77*s-1)/2)^2/2 + 0.104*s*((0.77*s-1)/2)) :
    w ≤ W p d H := by
  have t : 0 ≤ (0.77*s-1)/2 := by linarith
  have t' : (0.77*s-1)/2 ≤ T₀ p d := by unfold T₀; linarith [h.dp]
  have e : 0.104*s ≤ H*p :=
    mul_le_mul h.hl hp (by linarith) (by linarith [h.hl])
  unfold W
  linarith only [hw,mul_self_le_mul_self t t',
    mul_le_mul e t' t (by linarith : 0 ≤ H*p)]

theorem gBound (h : Inputs p d H r y ρ) {s v g δ : ℝ} (hs : 1.45 ≤ s) (hp : s ≤ p)
    (hv : v ≤ 8*(0.104*s)*(1-0.104*s))
    (hD : 0 < 0.582*s^2+2+v-8*δ)
    (hg : (v-2*δ)^2 ≤ (0.582*s^2+2+v-8*δ)*(v-g)) :
    g ≤ poly p H y δ 0 := by
  have e : 0.104*s ≤ H*p :=
    mul_le_mul h.hl hp (by linarith) (by linarith [h.hl])
  have v' : v ≤ V p H := by
    unfold V
    linarith only [hv,mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ 1-H*p-0.104*s by linarith [h.up])]
  have a : 0.582*s^2+2 ≤ A p H := by
    unfold A
    linarith only [mul_self_le_mul_self (by linarith : 0 ≤ s) hp,
      mul_nonneg (sub_nonneg.mpr h.hu) (sq_nonneg p)]
  have l : g ≤ (0.582*s^2+2+v-8*δ)*y^2-2*(v-2*δ)*y+v := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [hg,sq_nonneg ((0.582*s^2+2+v-8*δ)*y-(v-2*δ))]
  unfold poly
  linarith only [l,mul_le_mul_of_nonneg_right a (sq_nonneg y),
    mul_le_mul_of_nonneg_right v' (sq_nonneg (1-y))]

theorem fFactor (h : Inputs p d H r y ρ) {s : ℝ} (hs : 1.45 ≤ s) (hp : s ≤ p) :
    0 ≤ 3-0.65/s-1/s^2 ∧ 3-0.65/s-1/s^2 ≤ 3-2*ρ/p-1/p^2 := by
  have e : 0 < s := by linarith
  have e' : 0 < p := by linarith
  constructor
  · linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.65)
      (by norm_num : (0:ℝ) < 1.45) hs,div_le_div_of_nonneg_left zero_le_one
      (by norm_num : (0:ℝ) < 1.45^2)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.45) hs 2)]
  · linarith only [div_le_div₀ (by norm_num : (0:ℝ) ≤ 0.65) (by linarith [h.xu] : 2*ρ ≤ 0.65) e hp,
      div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < s^2)
        (pow_le_pow_left₀ e.le hp 2)]

theorem fNonneg (h : Inputs p d H r y ρ) : 0 ≤ F p ρ := by
  have e := fFactor h (le_refl _) h.pl
  have a : 0 ≤ p^2-1 := by nlinarith [h.pl]
  exact div_nonneg (mul_nonneg (mul_nonneg a (sq_nonneg _)) (e.1.trans e.2)) (by norm_num)

#print axioms bBounds
#print axioms gBound
#print axioms fNonneg
end
end Colouring.Matching
