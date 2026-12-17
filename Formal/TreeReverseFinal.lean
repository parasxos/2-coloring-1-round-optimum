module

public import TreeReverse
public import StrictCutFinal

@[expose] public section


/-! Reverse orientation from the refined tail inequality alone.
Positivity of the tail height and of H imply that the height is
strictly below t. The clipped fractions then give a scalar quadratic
envelope for H. -/

noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

private theorem reverse_estimate {q t u r s z l O H J : ℝ}
    (ht : 0 < t) (hd : t < q) (hu : 0 < u) (htu : t ≤ 1.47*u)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hz : z = r+s) (h₀ : z < 0.62)
    (ho : O ≤ q*t*z^2/4) (hc : 0.954*(q*t*u) < J+H)
    (hj : J ≤ q*t*u*(1-z/2)^2) (hp : 0 ≤ H) (hl : 0 < l)
    (hh : H ≤ l*(q*u*s+O-(q-t+l)*u*(1-r))) :
    z < 0.048 ∧ q-t ≤ 0.052*t := by
  let y := z+1.47*z^2/4
  have hq := ht.trans hd
  have hz₀ : 0 ≤ z := hz.symm ▸ add_nonneg hr hs
  have hy : y ≤ 1.23*z := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_right h₀.le hz₀,hz₀]
  have hy₀ : 0 ≤ y := by unfold y; positivity
  have he : q*u*z+O ≤ q*u*y := by
    unfold y
    linarith only [ho,mul_le_mul_of_nonneg_right htu (mul_nonneg hq.le (sq_nonneg z))]
  have hh₁ := nonneg_of_mul_nonneg_right (hp.trans hh) hl
  have hlt : l < t := by
    by_contra! h
    have hu₀ : 0 ≤ u*(1-r) := mul_nonneg hu.le (by linarith only [hz,h₀,hs])
    have hm := mul_nonneg (sub_nonneg.mpr h) hu₀
    have h₁ : y < 1 := by linarith only [hy,h₀]
    rw [hz] at he
    linarith only [he,hm,hh₁,mul_lt_mul_of_pos_left h₁ (mul_pos hq hu)]
  have he₁ : q*u*s+O-(q-t+l)*u*(1-r) ≤ q*u*y-(q-t+l)*u := by
    rw [hz] at he
    linarith only [he,mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg hu.le hr)]
  have h₁ : q-t ≤ q*y := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [he₁,hh₁,mul_pos hl hu]
  have hb : H ≤ q*t*u*y^2/4 := by
    have h₂ : H ≤ l*(q*u*y-(q-t+l)*u) :=
      hh.trans (mul_le_mul_of_nonneg_left he₁ hl.le)
    have h₃ := mul_nonneg (mul_nonneg hl.le hu.le)
      (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hlt.le))
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left h₂ ht.le,h₃,
      mul_nonneg (mul_nonneg hq.le hu.le) (sq_nonneg (t*y-2*l))]
  have h₄ : 0.954 < (1-z/2)^2+y^2/4 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hq ht) hu).le
    linarith only [hc,hj,hb]
  have h₅ : z < 0.048 := by
    by_contra! h
    linarith only [h₄,pow_le_pow_left₀ hy₀ hy 2,h,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₀.le)]
  have h₆ : y ≤ 0.049 := by
    unfold y
    linarith only [h₅,pow_le_pow_left₀ hz₀ h₅.le 2]
  exact ⟨h₅,by linarith only [h₁,mul_le_mul_of_nonneg_left h₆ hq.le,ht]⟩

theorem Selected.reverse_bounds {f : Rule} (h : Selected f)
    (hd : t f < q f) {l : ℝ} (hl : 0 < l)
    (hh : H f ≤ l*(W₀ f-l*(u f-T₀ f/t f))) :
    z₀ f < 0.048 ∧ q f-t f ≤ 0.052*t f := by
  have htu : t f ≤ 1.47*u f := by
    linarith only [h.cuts.2.2.1,h.cuts.2.2.2.2.2,hd]
  have hp := (qt h).2.2.2.2.2
  apply reverse_estimate (tpos h) hd (upos h) htu (r_pos h) (s_pos h) rfl
    (z_bound h) (overflow_product h) (value_lower h) (j_product h) hp hl
  have ha := s_id h
  have ht : T₀ f/t f = u f*r₀ f := by
    rw [r_id h,mul_assoc,mul_div_cancel_left₀ _ (tpos h).ne']
  unfold W₀ at hh
  rw [ht] at hh
  linarith only [hh,congrArg (fun x => l*x) ha]

theorem Selected.reverse_impossible {f : Rule} (h : Selected f)
    (hd : t f < q f) {l : ℝ} (hl : 0 < l)
    (hh : H f ≤ l*(W₀ f-l*(u f-T₀ f/t f))) : False := by
  obtain ⟨hz,hq⟩ := h.reverse_bounds hd hl hh
  unfold z₀ at hz
  have ha : s₀ f ≤ 0.048 := by linarith only [hz,r_pos h]
  have hb : r₀ f ≤ 0.048 := by linarith only [hz,s_pos h]
  apply h.no_reverse hd hq _ _ hl hh
  · rw [s_id h]
    linarith only [mul_le_mul_of_nonneg_left ha (mul_pos (qpos h) (upos h)).le]
  · rw [r_id h]
    linarith only [mul_le_mul_of_nonneg_left hb (mul_pos (tpos h) (upos h)).le]

#print axioms Selected.reverse_bounds
#print axioms Selected.reverse_impossible

end Colouring.Continuum
