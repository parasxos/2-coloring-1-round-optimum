module

public import SharpLargeActive

@[expose] public section


/-! K07. Height obstruction directly on the capped corner of the
actual shell. At zero gap the bound reduces to a single square. -/
noncomputable section
namespace Colouring.Continuum.Large
variable {K h p d b S:ℝ}

lemma corner_margin (hk:0<K) (hd:0≤d) (hh:K/8+2*d/5<h) (hp:p<K)
    (hu:d<p) : (K-p)*(p+d)^2 ≤ 4*p*h*(K-p+h) := by
  have hv : 0<p:=hd.trans_lt hu
  have hc : 0≤(p-0.75*K)^2+(2.04*p-K)*p := by
    linarith only [sq_nonneg (0.75*K-5*p/3),sq_nonneg p]
  have hs : 0≤p*(p-0.75*K)^2+(2.04*p-K)*d^2 := by
    apply nonneg_of_mul_nonneg_left _ hv
    linarith only [mul_nonneg hc (sq_nonneg d),mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ hd hu.le 2)) (sq_nonneg (p-0.75*K))]
  have he : 0<K/8+2*d/5:=by positivity
  have h₁:=mul_le_mul hh.le (add_le_add_right hh.le (K-p))
    (show 0≤K-p+(K/8+2*d/5) by linarith only [he,hp]) (he.trans hh).le
  linarith only [hs,mul_le_mul_of_nonneg_left h₁ hv.le,
    mul_nonneg (mul_nonneg hv.le hd) (sub_nonneg.mpr hu.le)]

lemma match_cap (hk:0<K) (hd:0≤d) (hd':d<h) (hh:K/8+2*d/5<h) (hu:d/K<0.3)
    (hp:0≤p) (hp':p≤K+h) (hb:0≤b) (hb':b≤K+h) (hs:0<S)
    (he:S≤ -K*(K+h-p)*b+firstPrice d h (K+h-b) (K+h-p)*b+p*max (b-h) 0*(K+h-p)) :
    p<K-d ∧ 0<b ∧ b<h ∧ S≤b*((K-p)*(d-b)-p*h) := by
  have hv:=hd.trans_lt hd'
  obtain ⟨hl,hw⟩:=cap_reduce hk hv.le hp hp' hb hb' he hs
  have hx:=sub_nonneg.mpr hl.le
  have hy : b<h := by
    by_contra! hbe
    rw [max_eq_left (sub_nonneg.mpr hbe)] at hw
    rcases le_or_gt (p+d) (2*h) with h'|h'
    · have h₁ : b*(p+d-b)≤h*(p+d-h) := by
        linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbe)
          (show p+d-h-b≤0 by linarith only [h',hbe])]
      linarith only [hw,hs,mul_le_mul_of_nonneg_left h₁ hx,
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hv.le) (sub_nonpos.mpr hd'.le),
        mul_nonneg hp (sq_nonneg h)]
    have hi:=corner_margin hk hd hh hl (by linarith only [hd',h'])
    linarith only [hw,hs,hi,mul_nonneg hx (sq_nonneg (2*b-(p+d)))]
  rw [max_eq_right (sub_nonpos.mpr hy.le),mul_zero,add_zero] at hw
  have hh':0<(K-p)*(d-b)-p*h := pos_of_mul_pos_right (hs.trans_le hw) hb
  have hb₀:0<b:=pos_of_mul_pos_left (hs.trans_le hw) hh'.le
  refine ⟨?_,hb₀,hy,hw⟩
  have hz:0<K-2*p:=pos_of_mul_pos_left
    (show 0<(K-2*p)*d by
      linarith only [hh',mul_nonneg hp (sub_nonneg.mpr hd'.le),mul_nonneg hx hb]) hd
  linarith only [(div_lt_iff₀ hk).mp hu,hz,hk]

#print axioms match_cap
end Colouring.Continuum.Large
