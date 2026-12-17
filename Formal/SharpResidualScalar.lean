module

public import Mathlib

@[expose] public section


/-! R09. Endpoint choice and orientation in the residual shell,
followed by a direct rational certificate for the short-arm bound. -/
namespace Colouring.Continuum.Residual

variable {α β h d u S : ℝ}

private lemma choose_first (ha:h<α) (hb:h<β) (hd:0<d) (hu:3*d≤u) (hh:0<h) (hs:0<S)
    (hm:S ≤ max ((α-h)*(β-h-d)*(u-α-β)-u*h*(h+d))
      ((α-h)*(β-h)*(u-α-β)-u*h^2-α*d*(u-d))) :
    S+u*h*(h+d) ≤ (α-h)*(β-h-d)*(u-α-β) := by
  have hp : 0 < u := by linarith only [hd,hu]
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have hα := hh.trans ha
  by_contra! hbad
  have he := (le_max_iff.mp hm).resolve_left (by linarith only [hbad])
  have ht : (α-h)*(α+β) ≤ α*d :=
    le_of_mul_le_mul_left (by linarith only [hbad,he] :
      d*((α-h)*(α+β)) ≤ d*(α*d)) hd
  have hv : 0 < u-α-β := pos_of_mul_pos_right
    (by linarith only [hs,he,mul_pos hp (sq_pos_of_pos hh),mul_pos (mul_pos hα hd) (show 0<u-d by linarith only [hu,hd])] :
      0 < (α-h)*(β-h)*(u-α-β)) (mul_pos h₁ h₂).le
  have hk : (α-h)*(β-h)*(u-α-β) ≤ α*d*(u-d) := by
    rcases le_total d (α+β) with ht'|ht'
    · exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hα,hh] :
        β-h≤α+β) h₁.le) ht) (by linarith only [ht']) hv.le (mul_pos hα hd).le
    have hu' : 0 ≤ u-d-(α+β) := by linarith only [ht',hu,hd]
    have hc : (α+β)*(u-α-β) ≤ d*(u-d) := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht') hu']
    calc
      _ ≤ α*(α+β)*(u-α-β) := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hh]) (by linarith only [hh,hα]) h₂.le hα.le) hv.le
      _ ≤ _ := by rw [mul_assoc,mul_assoc α d];exact mul_le_mul_of_nonneg_left hc hα.le
  linarith only [he,hk,hs,mul_pos hp (sq_pos_of_pos hh)]

private lemma orientation (ha:h<α) (hb:h<β) (hd:0<d) (hu:3*d≤u) (hh:0<h) (hs:0<S)
    (he : S+u*h*(h+d) ≤ (α-h)*(β-h-d)*(u-α-β))
    (hshort:h+d≤α→h+d<β) : h+d < β := by
  have hp : 0 < u := by linarith only [hd,hu]
  by_contra! hbad
  have hk : α<h+d := lt_of_not_ge (hbad.not_gt ∘ hshort)
  have hc : 0 ≤ d-(β-h) := by linarith only [hbad]
  have hi := sub_pos.mpr ha
  have h₀ : α+β-u ≤ 2*h := by linarith only [hbad,hk,hu,hd]
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul (show α-h ≤ d by linarith only [hk])
      (show d-(β-h) ≤ d by linarith only [hb]) hc hd.le) (show 0≤2*h by positivity)
  have hl := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hi.le hc)
  have hn := mul_le_mul_of_nonneg_right hu (mul_pos hd hh).le
  linarith only [he,ht,hl,hn,mul_pos hp (sq_pos_of_pos hh),hs,mul_pos (sq_pos_of_pos hd) hh]

lemma shell_cube (ha:h<α) (hb:h+d<β) (hab:α+β<u)
    (hm:S+u*h*(h+d) ≤ (α-h)*(β-h-d)*(u-α-β)) :
    27*(S+u*h*(h+d)) ≤ (u-2*h-d)^3 := by
  have hx := sub_pos.mpr ha
  have hy : 0 < β-h-d := by linarith only [hb]
  have hz : 0 < u-α-β := by linarith only [hab]
  have he : ∀ x y z:ℝ, 0<x → 0<y → 0<z → 27*(x*y*z) ≤ (x+y+z)^3 := by
    intro x y z x₀ y₀ z₀
    linarith only [mul_nonneg (sq_nonneg (x-y)) z₀.le,
      mul_nonneg (sq_nonneg (x+y-2*z)) (show 0≤4*x+4*y+z by positivity)]
  linarith only [he _ _ _ hx hy hz,hm]

private lemma short_arm (ha:h<α) (hb:h+d<β) (hab:α+β<u) (hh:0<h) (hs:0<S)
    (hm:S+u*h*(h+d) ≤ (α-h)*(β-h-d)*(u-α-β)) (hh':0.068*u≤h) : h+d≤α := by
  by_contra! hk
  have hv : 0 < u-α-β := by linarith only [hab]
  have hx := sub_pos.mpr ha
  have hy : 0 < β-h-d := by linarith only [hb]
  have hw : 0 < u-2*α := by linarith only [hk,hb,hab]
  have hp : 0 < u := by linarith only [hw,ha,hh]
  have h₀ := mul_nonneg hx.le (sq_nonneg (β-h-d-(u-α-β)))
  have h₁ : 4*u*h*α < (α-h)*(u-2*α)^2 := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤u-α-h-d by linarith only [hy,hv])
      (show u-α-h-d≤u-2*α by linarith only [hk]) 2) hx.le
    linarith only [hm,hs,h₀,he,mul_lt_mul_of_pos_left hk (mul_pos hp hh)]
  have h₂ : h*(u^2+4*α^2) < α*(u-2*α)^2 := by linarith only [h₁]
  have h₃ : α*(u-2*α)^2 ≤ 0.068*u*(u^2+4*α^2) := by
    linarith only [mul_nonneg hw.le (sq_nonneg (α-0.15*u)),
      mul_nonneg hp.le (sq_nonneg (2.144*α-0.31*u)),pow_pos hp 3]
  exact h₂.not_ge (h₃.trans (mul_le_mul_of_nonneg_right hh' (by positivity)))

theorem shell_scalar (ha:h<α) (hb:h<β) (hd:0<d) (hu:3*d≤u) (hh:0<h) (hs:0<S)
    (hm:S ≤ max ((α-h)*(β-h-d)*(u-α-β)-u*h*(h+d))
      ((α-h)*(β-h)*(u-α-β)-u*h^2-α*d*(u-d))) (hshort:h+d≤α→h+d<β) :
    S+u*h*(h+d) ≤ (α-h)*(β-h-d)*(u-α-β) ∧ α+β<u ∧ h+d<β ∧ h<u/8 ∧
      (0.068*u ≤ h → h+d ≤ α) := by
  have hp : 0 < u := by linarith only [hd,hu]
  have hm' := choose_first ha hb hd hu hh hs hm
  have hb' := orientation ha hb hd hu hh hs hm' hshort
  have hv := pos_of_mul_pos_right ((add_pos hs (mul_pos (mul_pos hp hh) (add_pos hh hd))).trans_le hm')
    (mul_pos (sub_pos.mpr ha) (show 0<β-h-d by linarith only [hb'])).le
  have hab : α+β<u := by linarith only [hv]
  refine ⟨hm',hab,hb',?_,short_arm ha hb' hab hh hs hm'⟩
  have hc := shell_cube ha hb' hab hm'
  by_contra! hh'
  have he := pow_le_pow_left₀ (show 0≤u-2*h-d by linarith only [ha,hb',hab])
    (show u-2*h-d ≤ 3*u/4 by linarith only [hh',hd]) 3
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' 2) hp.le
  linarith only [hc,he,hk,hs,mul_pos (mul_pos hp hh) hd]

theorem shell_count {n:ℕ} {t u e d h:ℝ} (ht:0.251<t) (hu:u<0.42) (he:e<d)
    (hd:0<d) (hd':d≤0.08) (hh:h=t-(n:ℝ)*e) (hx:h<u/8) : 3≤n := by
  by_contra! hn
  have he' : (n:ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
  linarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right he' hd.le,hd',ht,hu,hh,hx]

#print axioms shell_scalar
#print axioms shell_count
end Colouring.Continuum.Residual
