module

public import SharpEndpoint
public import Target

@[expose] public section


/-!
Scalar parts of the revised C09, C14a and B01 from
verification/review-v1/cap.md at 52301d3. The cap replaces the
large interval calculation in the earlier C14.
-/
namespace Colouring.Sharp
noncomputable section

open Colouring.Tree

private theorem from_balance {q t d A B J : ℝ} (hb : BottomBalance d q t A B J) :
    (t-d)*A ≤ (q-d)*(t-d)*(1-q-t-d) - d^2*(1-d) ∧
    (q-d)*B ≤ (q-d)*(t-d)*(1-q-t-d) - d^2*(1-d) ∧
    (t-d)*A+(q-d)*B-J = (q-d)*(t-d)*(1-q-t-d) - d^2*(1-d) := by
  obtain ⟨_,_,_,_,ha,hb,he⟩ := hb
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem geometry {d τ c h K : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (hc : 0 < c) (hh : 0 < h) (he : c+h+K=τ)
    (hm : d^2*τ ≤ c*h*(K-2*d)) :
    0 < K-2*d ∧ d*τ ≤ (c+h)*K/2 := by
  have hu : 0 < K-2*d := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hh).le h',
      mul_pos (pow_pos hd 2) ht]
  refine ⟨hu,?_⟩
  have hs : d^2*τ ≤ ((c+h)/2)^2*(K-2*d) :=
    hm.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c-h)]) hu.le)
  rw [← he] at hs ⊢
  apply le_of_mul_le_mul_right _ (show 0 < (c+h)/2+d by positivity)
  linarith only [hs]

private theorem separation_scalar {d τ c h K a b : ℝ}
    (hd : 0.08499 < d) (hd' : d ≤ 1/9) (ht : τ = 1-d)
    (hc : 0 < c) (hh : 0 < h) (he : c+h+K=τ)
    (hm : d^2*τ ≤ c*h*(K-2*d))
    (ha : a ≤ K) (hb : b ≤ K)
    (hcost : d^2*τ*K ≤ c*h*((K-2*d-a-b)*K + a*b)) :
    a+b < K-2*d := by
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < τ := by linarith
  obtain ⟨hu,hg⟩ := geometry hd0 ht0 hc hh he hm
  have hK : 0.195 < K := by
    by_contra! h'
    have h₁ := mul_le_mul_of_nonneg_right h' (show 0 ≤ τ-K-0.195 by linarith)
    have h₂ := mul_le_mul hd.le (show 8/9 ≤ τ by linarith) (by norm_num) hd0.le
    rw [show c+h=τ-K by linarith] at hg
    linarith
  by_contra! hs
  have hmax : 4*((K-2*d-a-b)*K + a*b) ≤ (K-2*d)^2 := by
    have h₃ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4*K-(a+b)-(K-2*d) by linarith)
    linarith only [sq_nonneg (a-b),h₃]
  have hupper : 4*d^2*τ*K ≤ ((τ-2*d)^2/8)^2 := by
    calc
      _ ≤ c*h*(K-2*d)^2 := by linarith only [hcost,mul_le_mul_of_nonneg_left hmax (mul_pos hc hh).le]
      _ ≤ ((c+h)*(K-2*d)/2)^2 := by
        linarith only [mul_nonneg (sq_nonneg (c-h)) (sq_nonneg (K-2*d))]
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [← he]
        linarith only [sq_nonneg ((c+h)-(K-2*d))]
  have hl : 4*0.08499^2*(8/9)*0.195 ≤ 4*d^2*τ*K := by
    have ht' : 8/9 ≤ τ := by linarith
    gcongr
  have hh' : ((τ-2*d)^2/8)^2 ≤ (((1-3*0.08499:ℝ)^2)/8)^2 := by
    have hx : 0 ≤ τ-2*d := by linarith
    have hy : τ-2*d ≤ 1-3*0.08499 := by linarith
    gcongr
  exact (by norm_num : ¬ 4*(0.08499:ℝ)^2*(8/9)*0.195 ≤ (((1-3*0.08499)^2)/8)^2)
    (hl.trans (hupper.trans hh'))

/-- C09, before deletion. Only the C01 range and C04 balance and
product bound are used. -/
theorem exterior_separation {q t d A B J : ℝ} (hd : 0.08499 < d) (hd' : d ≤ 1/9)
    (hbal : BottomBalance d q t A B J) (hj : J ≤ A*B/(1-q-t+d)) :
    q + A/(q-d) + t + B/(t-d) < 1-d := by
  obtain ⟨ha,hb,he⟩ := from_balance hbal
  obtain ⟨hq,ht,hA,hB,_⟩ := hbal
  have hc := sub_pos.mpr hq
  have hh := sub_pos.mpr ht
  have hτ : 0 < 1-d := by linarith
  have hm : d^2*(1-d) ≤ (q-d)*(t-d)*((1-q-t+d)-2*d) :=
    by linarith [mul_nonneg hh.le hA]
  have hu := (geometry (by linarith : 0 < d) hτ hc hh (by ring) hm).1
  have hk : 0 < 1-q-t+d := by linarith
  have hA' : A/(q-d) ≤ 1-q-t+d := by
    apply (div_le_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hh
    linarith [mul_pos (mul_pos hc hh) (by linarith : 0 < d),mul_nonneg (sq_nonneg d) hτ.le]
  have hB' : B/(t-d) ≤ 1-q-t+d := by
    apply (div_le_iff₀ hh).mpr
    apply le_of_mul_le_mul_left _ hc
    linarith [mul_pos (mul_pos hc hh) (by linarith : 0 < d),mul_nonneg (sq_nonneg d) hτ.le]
  have hcost : d^2*(1-d)*(1-q-t+d) ≤ (q-d)*(t-d)*
      (((1-q-t+d)-2*d-A/(q-d)-B/(t-d))*(1-q-t+d) + A/(q-d)*(B/(t-d))) := by
    have hx := (le_div_iff₀ hk).mp hj
    have hy := congrArg (· * (1-q-t+d)) he
    field_simp
    linarith only [hx,hy]
  linarith [separation_scalar hd hd' rfl hc hh (by ring) hm hA' hB' hcost]

private theorem cap_polynomial {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (hz : 0 ≤ z) (hxp : x ≤ p*(1-2*p)) (hzp : z ≤ p^2) :
    5/864 + x^2*(z+2*x/3)/8 ≤ 310405/50937984 := by
  let a := 4*p*(1-2*p)
  let b := p*(2-p)
  have h₀ : 0 ≤ 1-2*p := nonneg_of_mul_nonneg_right (hx.trans hxp) hp
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := mul_nonneg hp.le (by linarith)
  have h1 : 2*a+b ≤ 25/17 := by unfold a b; nlinarith [sq_nonneg (p-5/17)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 := mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+8*a by positivity)
  calc
    _ ≤ 5/864 + (p*(1-2*p))^2*(p^2+2*(p*(1-2*p))/3)/8 := by gcongr
    _ = 5/864 + a^2*b/384 := by unfold a b; ring
    _ ≤ _ := by linarith only [h2,h3]

/-- C14a. The deletion inequality from C12 is an input. -/
theorem coefficient_cap {q t d A B J γ : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hbal : BottomBalance d q t A B J)
    (hdelete : γ ≤ 5/864+d^2/(8*(1-d)^4)*((q-d)*(t-d)+2*(1-d)*d/3)) :
    γ ≤ 310405/50937984 := by
  obtain ⟨ha,_,_⟩ := from_balance hbal
  obtain ⟨hq,ht,hA,_,_⟩ := hbal
  have hc := sub_pos.mpr hq
  have hh := sub_pos.mpr ht
  have hτ := sub_pos.mpr hd'
  have hm : d^2*(1-d) ≤ (q-d)*(t-d)*((1-q-t+d)-2*d) :=
    by linarith [mul_nonneg hh.le hA]
  have hg := (geometry hd hτ hc hh (by ring) hm).2
  let x := d/(1-d)
  let p := ((q-d)+(t-d))/(2*(1-d))
  let z := (q-d)*(t-d)/(1-d)^2
  have hxp : x ≤ p*(1-2*p) := by
    unfold x p
    field_simp
    linarith only [hg]
  have hzp : z ≤ p^2 := by
    unfold z p
    field_simp
    nlinarith [sq_nonneg (q-t)]
  refine hdelete.trans (le_trans ?_ (cap_polynomial (by unfold x; positivity)
    (by unfold p; positivity) (by unfold z; positivity) hxp hzp))
  unfold x z
  exact le_of_eq (by field_simp)

def station (γ k : ℝ) := (8-768*γ)*k^3-9*k^2+6*k-1

/-- B01, root and exact local estimates on the whole comparison
interval. The feasibility of the unrestricted binary trial is S07. -/
structure BinaryMinimum (γ k : ℝ) : Prop where
  lower : 0.25462 < k
  upper : k < 0.2554
  stationary : station γ k = 0
  unique : ∀ x : ℝ, 0.254 ≤ x → x ≤ 0.42 → station γ x = 0 → x = k
  euler : 1-4*binary γ k = ((1-k)/2)^2*k
  left : ∀ x : ℝ, 0.254 ≤ x → x ≤ 0.42 →
    0.227*((x-k)/2)^2 ≤ binary γ x - binary γ k
  right : ∀ x : ℝ, 0.254 ≤ x → x ≤ 0.30 →
    0.307*((x-k)/2)^2 ≤ binary γ x - binary γ k

private theorem secant_positive {γ x y : ℝ}
    (hg : γ ≤ 0.006144) (hx : x ≤ 0.42) (hy : y ≤ 0.42) :
    0 < (8-768*γ)*(x^2+x*y+y^2)-9*(x+y)+6 := by
  have ha : 3.25 ≤ 8-768*γ := by linarith
  have hb : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y)]
  have he := mul_le_mul_of_nonneg_right ha hb
  linarith only [he,hx,hy,sq_nonneg (x-y),sq_nonneg (x+y-0.84)]

private theorem curvature {γ k x X c : ℝ} (hg : γ ≤ 0.006144)
    (hk : k < 0.256) (he : station γ k = 0) (hx : x ≤ X) (hX : X ≤ 0.42)
    (hc : c ≤ 1-X-2*0.256 + 0.272*(X^2+2*X*0.256+3*0.256^2)) :
    c*((x-k)/2)^2 ≤ binary γ x - binary γ k := by
  have hp : 0 ≤ x^2+2*x*k+3*k^2 := by nlinarith [sq_nonneg (x+k)]
  have hl := mul_le_mul_of_nonneg_right (show 0.272 ≤ 2/3 - 64*γ by linarith) hp
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-0.272*(X+x+2*k) by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hk.le)
    (show 0 ≤ 2-0.272*(2*X+3*(0.256+k)) by linarith)
  have hq : c ≤ 1-x-2*k + (2/3-64*γ)*(x^2+2*x*k+3*k^2) := by
    linarith only [hl,h1,h2,hc]
  unfold station at he
  unfold binary
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg ((x-k)/2)),congrArg ((x-k) * ·) he]

theorem binary_minimum {γ : ℝ} (hl : 0.006019 ≤ γ) (hu : γ ≤ 0.006144) :
    ∃ k, BinaryMinimum γ k := by
  have h1 : station γ 0.25462 < 0 := by unfold station; linarith
  have h2 : 0 < station γ 0.2554 := by unfold station; linarith
  obtain ⟨k,⟨hlk,huk⟩,he⟩ := intermediate_value_Icc (f := station γ)
    (show (0.25462:ℝ) ≤ 0.2554 by norm_num) (by unfold station; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (station γ 0.25462) (station γ 0.2554) from ⟨h1.le,h2.le⟩)
  have hlo : 0.25462 < k := hlk.lt_of_ne (by intro h; rw [h,he] at h1; exact lt_irrefl _ h1)
  have hhi : k < 0.2554 := huk.lt_of_ne (by intro h; rw [← h,he] at h2; exact lt_irrefl _ h2)
  refine ⟨k,hlo,hhi,he,?_,?_,?_,?_⟩
  · intro x _ hx hx'
    have hp := secant_positive hu hx (show k ≤ 0.42 by linarith)
    unfold station at he hx'
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-k)*((8-768*γ)*(x^2+x*k+k^2)-9*(x+k)+6) = 0 by
      linarith only [he,hx'])).resolve_right hp.ne'
  · rw [stationary_binary (show (8-768*γ)*k^3-9*k^2+6*k-1=0 from he)]
    ring
  · intro x _ hx
    exact curvature hu (by linarith) he hx le_rfl (by norm_num)
  · intro x _ hx
    exact curvature hu (by linarith) he hx (by norm_num) (by norm_num)

theorem BinaryMinimum.bounds {γ k : ℝ} (h : BinaryMinimum γ k) :
    0.37230 < (1-k)/2 ∧ (1-k)/2 < 0.37269 := by
  constructor <;> linarith [h.lower,h.upper]

theorem BinaryMinimum.minimal {γ k : ℝ} (h : BinaryMinimum γ k)
    {x : ℝ} (hx : 0.254 ≤ x) (hx' : x ≤ 0.42) : binary γ k ≤ binary γ x :=
  sub_nonneg.mp ((show 0 ≤ 0.227*((x-k)/2)^2 by positivity).trans (h.left x hx hx'))

/-- The lower endpoint at the exact tree coefficient matches the
same algebraic parameter as the attained construction. -/
theorem tree_station : BinaryMinimum gammaT u := by
  obtain ⟨k,h⟩ := binary_minimum (show 0.006019 ≤ gammaT by linarith [gamma_bounds.1])
    (by linarith [gamma_bounds.2])
  obtain ⟨_,_,hl,hh,_⟩ := parameters
  rw [h.unique u (by linarith) (by linarith) u_contact]
  exact h

theorem binary_minimum_of_deletion {q t d A B J γ : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hbal : BottomBalance d q t A B J) (hg : gammaT ≤ γ)
    (hdelete : γ ≤ 5/864+d^2/(8*(1-d)^4)*((q-d)*(t-d)+2*(1-d)*d/3)) :
    ∃ k, BinaryMinimum γ k :=
  binary_minimum (by linarith [gamma_bounds.1])
    (by linarith [coefficient_cap hd hd' hbal hdelete])

private theorem monotone_price {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x^3*(4-3*x) ≤ y^3*(4-3*y) := by
  have hy' := hx.trans hxy
  have hx' := hxy.trans hy
  have h : 0 ≤ 4*(x^2+x*y+y^2)-3*(x+y)*(x^2+y^2) := by
    linarith only [sq_nonneg (x-y),
      mul_le_mul_of_nonneg_right hx' (sq_nonneg x),
      mul_le_mul_of_nonneg_right hy (sq_nonneg y),
      mul_le_mul_of_nonneg_right hx' (mul_nonneg hx hy'),
      mul_le_mul_of_nonneg_right hy (mul_nonneg hx hy')]
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

/-- C01. For a supporting contact price at most one, the non-strict
lower bound on agreement already separates the price from one. -/
theorem contact_price {γ τ m a : ℝ} (hg : gammaT ≤ γ) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : Contact γ τ m a) (hp : 13/54 ≤ 1-2*m+2*a) : 0.08499 < 1-τ := by
  obtain ⟨hm,ha,_⟩ := ht.moments hτ
  by_contra! h
  have hc := monotone_price (x := 1-0.08499) (by norm_num) (by linarith : 1-0.08499 ≤ τ) hτ'
  have hg' : 0.006019297417 ≤ γ := gamma_bounds.1.le.trans hg
  have hl := mul_le_mul hg' hc (by norm_num) (by linarith)
  linarith only [hl,hp,hm,ha]

end
end Colouring.Sharp
