module

public import SharpLargeBounds

@[expose] public section


/-! A12. Exact rescaling from interval lengths to units of u. -/
noncomputable section
namespace Colouring.Continuum.Large

variable {u d h p b Y s : ℝ} (hu : 0 < u)

include hu

lemma scale_last :
    lastPrice u d h p b = u^2*lastPrice 1 (d/u) (h/u) (p/u) (b/u) := by
  have he : u*max (p/u-(1-d/u)) 0 = max (p-(u-d)) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le,mul_zero]
    congr 1
    field_simp
  unfold lastPrice
  rw [mul_max_of_nonneg _ _ (sq_nonneg u),mul_zero,← he]
  congr 1
  field_simp

lemma scale_cap : p*max (b-h) 0 = u^2*(p/u*max (b/u-h/u) 0) := by
  have he : u*max (b/u-h/u) 0 = max (b-h) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le,mul_zero,mul_sub,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne']
  rw [← he]
  field_simp

lemma scale_corner
    (hs : 0 < s → s ≤ -u*(u+h-p)*b+firstPrice d h (u+h-b) (u+h-p)*b+
      u^2*Y*(u+h-p)) (hp : 0 < s/u^3) :
    s/u^3 ≤ -(1+h/u-p/u)*(b/u)+firstPrice (d/u) (h/u) (1+h/u-b/u) (1+h/u-p/u)*(b/u)+
      Y*(1+h/u-p/u) := by
  have hs' := hs (by simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < u^3)).mp hp)
  rw [div_le_iff₀ (by positivity : 0 < u^3)]
  refine hs'.trans_eq ?_
  have he : u*max (1+h/u-p/u-h/u) 0 = max (u+h-p-h) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le,mul_zero]
    congr 1
    field_simp
  unfold firstPrice
  rw [← he]
  field_simp

lemma unscale {c : ℝ} (hc : c ≤ u+h) : c/u ≤ 1+h/u := by
  rw [div_le_iff₀ hu,add_mul,div_mul_cancel₀ _ hu.ne',one_mul]
  exact hc

lemma scale_absolute (hd : 0.19 ≤ d/u) (hd' : d/u ≤ 0.813) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ u+h) (hb : 0 ≤ b) (hb' : b ≤ u+h)
    (hs : 0 < s → s ≤ -u*(u+h-p)*b+firstPrice d h (u+h-b) (u+h-p)*b+
      lastPrice u d h p b*(u+h-p)) : s ≤ u^3*G (d/u) := by
  rw [scale_last hu] at hs
  have he := absolute_bound hd hd' (div_nonneg hh hu.le) (div_nonneg hp hu.le)
    (unscale hu hp') (div_nonneg hb hu.le) (unscale hu hb') (scale_corner hu hs)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < u^3)).mp he

lemma scale_capped (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ u+h) (hb : 0 ≤ b) (hb' : b ≤ u+h)
    (hs : 0 < s → s ≤ -u*(u+h-p)*b+firstPrice d h (u+h-b) (u+h-p)*b+
      p*max (b-h) 0*(u+h-p)) (hl : u*Matching.L (d/u) ≤ h) :
    s ≤ u*d^2/4 := by
  rw [scale_cap hu] at hs
  rw [mul_comm] at hl
  have he := capped_bound (div_nonneg hd hu.le) (div_nonneg hh hu.le) (div_nonneg hp hu.le)
    (unscale hu hp') (div_nonneg hb hu.le) (unscale hu hb') (scale_corner hu hs)
    ((le_div_iff₀ hu).mpr hl)
  refine ((div_le_iff₀ (by positivity : 0 < u^3)).mp he).trans_eq ?_
  field_simp

#print axioms scale_absolute
#print axioms scale_capped
end Colouring.Continuum.Large
