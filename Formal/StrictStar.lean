module

public import Colouring.Cancel

@[expose] public section


/-!
A quantitative, purely finite stability lemma for cancellative 3-graphs.
The very small constants permit bounding all triples touching a residual
vertex by a union bound. All vertex and ordered triple counts are exact.
-/

namespace Colouring.Strict
open Finset Cancel
open scoped Classical
noncomputable section

private theorem scale {n k t m s q a b c : ℕ} (hk : 0 < k) (kn : k ≤ n)
    (ht : 10^40 * (2*n^3) < 10^40 * (9*t) + k^3) (pos : 0<t)
    (cauchy : t^2 ≤ m*q) (weighted : 3*q ≤ t*s)
    (missing : a^2+b^2+c^2+m ≤ n^2) (hs : a+b+c = s) (sn : s ≤ n) :
    10^15*n ≤ 10^15*s + k ∧
    (10^15*n ≤ 3*10^15*a+k ∧ 3*10^15*a ≤ 10^15*n+k) ∧
    (10^15*n ≤ 3*10^15*b+k ∧ 3*10^15*b ≤ 10^15*n+k) ∧
    (10^15*n ≤ 3*10^15*c+k ∧ 3*10^15*c ≤ 10^15*n+k) := by
  have lower : 3*t ≤ m*s := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      3 * t * t = 3 * t^2 := by ring
      _ ≤ 3 * (m*q) := by gcongr
      _ = m * (3*q) := by ring
      _ ≤ m * (t*s) := by gcongr
      _ = _ := by ring
  zify at hk kn ht lower missing hs sn ⊢
  let V := ((a:ℤ)-b)^2 + ((b:ℤ)-c)^2 + ((c:ℤ)-a)^2
  have vp : 0 ≤ V := by dsimp [V]; positivity
  have ss : 0 ≤ (s:ℤ) := by positivity
  have hull : 3*(m:ℤ) + (s:ℤ)^2 + V ≤ 3*(n:ℤ)^2 := by
    rw [← hs]
    dsimp [V]
    nlinarith only [missing]
  have deficit : 10^40 * (((n:ℤ)-s)^2*(2*n+s) + V*s) < (k:ℤ)^3 := by
    nlinarith only [ht, lower, mul_le_mul_of_nonneg_right hull ss]
  have first : 10^17*(n:ℤ) ≤ 10^17*s+k := by
    by_contra! h
    have hh := mul_le_mul (show (k:ℤ)^2 ≤ (10^17*((n:ℤ)-s))^2 by
      exact pow_le_pow_left₀ (by omega) (by linarith) 2)
      (show (k:ℤ) ≤ 2*n+s by omega) (by omega) (by positivity)
    nlinarith only [deficit, hh, mul_nonneg vp ss, show (0:ℤ) ≤ (k:ℤ)^3 by positivity]
  have bound : 10^34*V < (k:ℤ)^2 := by
    by_contra! h
    have hh := mul_le_mul h (show (k:ℤ) ≤ 2*s by omega) (by omega) (by positivity)
    nlinarith only [deficit, hh, mul_nonneg vp ss,
      mul_nonneg (sq_nonneg ((n:ℤ)-s)) (show (0:ℤ) ≤ 2*n+s by omega), show (0:ℤ) ≤ (k:ℤ)^3 by positivity]
  have aux (x y : ℤ) (h : (x-y)^2 ≤ V) : 10^17*x ≤ 10^17*y+k ∧ 10^17*y ≤ 10^17*x+k := by
    constructor <;> by_contra! he
    · nlinarith only [h, bound, pow_le_pow_left₀ (show (0:ℤ) ≤ k by omega)
        (show (k:ℤ) ≤ 10^17*(x-y) by linarith) 2]
    · nlinarith only [h, bound, pow_le_pow_left₀ (show (0:ℤ) ≤ k by omega)
        (show (k:ℤ) ≤ 10^17*(y-x) by linarith) 2]
  have ab := aux a b (by dsimp [V]; linarith [sq_nonneg ((b:ℤ)-c),sq_nonneg ((c:ℤ)-a)])
  have bc := aux b c (by dsimp [V]; linarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((c:ℤ)-a)])
  have ca := aux c a (by dsimp [V]; linarith [sq_nonneg ((b:ℤ)-c),sq_nonneg ((a:ℤ)-b)])
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
def Close (n k x : ℕ) : Prop :=
  10^15*n ≤ 3*10^15*x+k ∧ 3*10^15*x ≤ 10^15*n+k

theorem anchor (H : Family V) {k : ℕ} (hk : 0 < k) (kn : k ≤ Fintype.card V)
    (ht : 10^40 * (2*(Fintype.card V)^3) < 10^40 * (9*(triples H).card) + k^3) :
    ∃ a b c, H.edge a b c ∧ Close (Fintype.card V) k (d H a b) ∧
      Close (Fintype.card V) k (d H b c) ∧ Close (Fintype.card V) k (d H c a) := by
  have pos : 0 < (triples H).card := by
    have h : k^3 ≤ (Fintype.card V)^3 := by gcongr
    have : 0 < k^3 := by positivity
    omega
  obtain ⟨⟨a,b,c⟩,habc,hmax⟩ :=
    Finset.exists_max_image (triples H) (cyclicWeight (d H)) (Finset.card_pos.mp pos)
  have he := (mem_triples ..).mp habc
  have hc := local_shadow H he
  have hw := Finset.sum_le_sum hmax
  simp only [Finset.sum_const, nsmul_eq_mul] at hw
  rw [weight_sum] at hw
  exact ⟨a,b,c,he,(scale hk kn ht pos (shadow_cauchy H) hw hc.1 rfl hc.2).2⟩

end
end Colouring.Strict
