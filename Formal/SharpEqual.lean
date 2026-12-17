module

public import SharpCap

@[expose] public section


/-! E02 and the scalar conclusion of E03. The functional inputs from
the equal-cut plateau, truncation and reweighting lemmas are listed
explicitly. The quadratic area estimate uses a single comparison
instead of iterating the numerical update. -/

namespace Colouring.Sharp
noncomputable section

def base (w : ℝ) := w^2*(1-2*w)

/-- At equal cuts, the normalized plateau variables are z = 1 - √ρ
and ξ = (e+d)/w. The tilt coefficient w/(1-2w) is kept explicit. -/
structure EqualPlateau (w j H z ξ : ℝ) : Prop where
  z0 : 0 ≤ z
  z1 : z ≤ 1
  ξ0 : 0 ≤ ξ
  mass : j = base w*(1-z)^2
  total : j+H ≤ base w - (base w-j)/10
  support : j+H ≤ (2-ξ)*j
  correction : H ≤ base w*(-ξ^2/4+2*ξ*z+(1+w/(1-2*w)*ξ)*z^2)

private theorem normalized_plateau {z ξ R : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hx : 0 ≤ ξ) (hr : R ≤ 1.47)
    (ht : 0.954 < 1-(1-(1-z)^2)/10) (hs : 0.954 < (2-ξ)*(1-z)^2)
    (hc : 0.954 < (1-z)^2 + (-ξ^2/4+2*ξ*z+(1+R*ξ)*z^2)) :
    -ξ^2/4+2*ξ*z+(1+R*ξ)*z^2 ≤ 0.069*(1-(1-z)^2) := by
  have he := mul_le_mul_of_nonneg_right hr (mul_nonneg hx (sq_nonneg z))
  have hz1 : z < 0.27 := by
    by_contra! h
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr hz') (show 1-z ≤ 0.73 by linarith) 2]
  have hz2 : z < 0.2 := by
    by_contra! h
    have hξ : ξ ≤ 0.51 := by
      by_contra! hh
      have hh' := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (1-z))
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr hz') (show 1-z ≤ 0.8 by linarith) 2]
    have h1 := mul_le_mul_of_nonneg_right hξ hz
    have h2 := mul_le_mul_of_nonneg_right hξ (sq_nonneg z)
    have h3 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz1.le)
    linarith only [h1,h2,h3,h,hz1,he,hc,sq_nonneg ξ]
  have hsq : -ξ^2/4+2*ξ*z+(1+R*ξ)*z^2 ≤ (1+(2+1.47*z)^2)*z^2 := by
    linarith only [he,sq_nonneg (ξ/2-(2+1.47*z)*z)]
  have hz3 : z < 0.026 := by
    by_contra! h
    have h1 : (2+1.47*z)^2 ≤ (2+1.47*0.2:ℝ)^2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
    have h3 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz2.le)
    linarith only [h2,h3,h,hz2,hsq,hc]
  have h1 : (2+1.47*z)^2 ≤ (2+1.47*0.026:ℝ)^2 := by gcongr
  linarith only [hsq,mul_le_mul_of_nonneg_right h1 (sq_nonneg z),
    mul_le_mul_of_nonneg_left hz3.le hz,hz]

private theorem base_le {w : ℝ} (hw : 0 ≤ w) : base w ≤ 1/27 := by
  unfold base
  linarith only [mul_nonneg (sq_nonneg (w-1/3)) (show 0 ≤ 2*w+1/3 by positivity)]

private theorem base_anti {u v : ℝ} (hu : 1/3 ≤ u) (hv : u ≤ v) :
    base v ≤ base u := by
  have hh : 0 ≤ 2*(u^2+u*v+v^2)-u-v := by
    nlinarith [sq_nonneg (u-1/3),sq_nonneg (v-1/3)]
  unfold base
  linarith only [mul_nonneg (sub_nonneg.mpr hv) hh]

theorem BinaryMinimum.base_lower {γ k : ℝ} (h : BinaryMinimum γ k) :
    0.03536 < base ((1-k)/2) := by
  have h1 : 0.03536 < base 0.37269 := by unfold base; norm_num
  exact h1.trans_le (base_anti (by linarith [h.bounds.1]) h.bounds.2.le)

theorem plateau_bound {w j H z ξ : ℝ} (hw : 0.29 < w) (hw' : w < 0.373)
    (hg : 0.03536 < j+H) (hp : EqualPlateau w j H z ξ) :
    H ≤ 0.069*(base w-j) := by
  have hR : 0 < base w := by unfold base; exact mul_pos (by positivity) (by linarith)
  have hn : 0.954*base w < j+H := by linarith [base_le (by linarith : 0 ≤ w)]
  have hr : w/(1-2*w) ≤ 1.47 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he := normalized_plateau hp.z0 hp.z1 hp.ξ0 hr
    (by apply lt_of_mul_lt_mul_left _ hR.le; linarith only [hp.mass,hp.total,hn])
    (by apply lt_of_mul_lt_mul_left _ hR.le; rw [hp.mass] at hn; have h := hp.support
        rw [hp.mass] at h; linarith only [hn,h])
    (by apply lt_of_mul_lt_mul_left _ hR.le; linarith only [hn,hp.mass,hp.correction])
  linarith only [hp.mass,hp.correction,mul_le_mul_of_nonneg_left he hR.le]

private theorem improve {E m c B : ℝ} (_he : 0 ≤ E) (hm : 0 ≤ m) (hm' : m ≤ c)
    (h1 : E ≤ 5*1.075*m) (h2 : E ≤ 1.075*m + 12*E^2)
    (hb : 0 ≤ B) (hc : 12*(5*1.075 + B)*c < 1)
    (h3 : 1.075 + 12*B^2*c ≤ B) : E ≤ B*m := by
  by_contra! h
  have hp : 0 < 1-12*(E+B*m) := by
    linarith only [h1,hc,mul_le_mul_of_nonneg_left hm' (show 0 ≤ 5*1.075+B by positivity)]
  have he' := mul_pos hp (sub_pos.mpr h)
  linarith only [h2,he',mul_le_mul_of_nonneg_right h3 hm,
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ B^2*m by positivity)]

private theorem tangent {w v : ℝ} (hw : 0 < w) (hl : 0.37230 < v) (hu : v < 0.37269)
    (hm : 0 ≤ (base w - base v)/w) :
    w ≤ v ∧ (base w-base v)/w ≤ (0.238-2*(v-w))*(v-w) := by
  have he : (base w-base v)/w ≤ (6*v-2-2*(v-w))*(v-w) := by
    apply (div_le_iff₀ hw).mpr
    unfold base
    linarith only [mul_nonneg (show 0 ≤ 1-2*v by linarith) (sq_nonneg (v-w))]
  have hh : w ≤ v := by
    by_contra! h
    linarith only [hm,he,mul_neg_of_pos_of_neg (show 0 < 6*v-2-2*(v-w) by linarith)
      (sub_neg.mpr h)]
  exact ⟨hh,he.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hh))⟩

private theorem area_bound {w v E m : ℝ}
    (hw : 0 < w) (hl : 0.37230 < v) (hu : v < 0.37269)
    (hm : 0 ≤ m) (hm' : m = (base w-base v)/w)
    (he : 0 ≤ E) (h1 : E ≤ 5*1.075*m) (h2 : E ≤ 1.075*m + 12*E^2) :
    w ≤ v ∧ (w ≤ 0.35 → E ≤ (1.2*0.194)*(v-w)) ∧
      (0.35 ≤ w → E ≤ (1.15*0.238)*(v-w)) := by
  obtain ⟨hwv,ht⟩ := tangent hw hl hu (hm'.symm ▸ hm)
  rw [← hm'] at ht
  refine ⟨hwv,?_,?_⟩
  · intro hh
    have hc : m ≤ 0.0071 := by linarith only [ht,sq_nonneg (v-w-0.0595)]
    have hi := improve he hm hc h1 h2 (B := 1.2) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hi,ht,mul_le_mul_of_nonneg_right
      (show 0.238-2*(v-w) ≤ 0.194 by linarith) (sub_nonneg.mpr hwv)]
  · intro hh
    have hc : m ≤ 0.0045 := by
      linarith only [ht,sq_nonneg (v-w-0.02269),hu,hh]
    have hi := improve he hm hc h1 h2 (B := 1.15) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hi,ht,sq_nonneg (v-w)]

private theorem force_zero {c r B d E g U : ℝ}
    (he : 0 ≤ E) (hr : 0 ≤ r) (hr' : r ≤ U)
    (hb : E ≤ B*d) (hb' : (1+U/2+U^2)*B^2 < c)
    (hl : c*d^2 ≤ g) (hu : g ≤ (1+r/2+r^2)*E^2) : d = 0 := by
  by_contra h
  have hU := hr.trans hr'
  have h1 : (1+r/2+r^2)*E^2 ≤ (1+U/2+U^2)*(B*d)^2 := by gcongr
  linarith only [h1,hl,hu,mul_lt_mul_of_pos_right hb' (sq_pos_of_ne_zero h)]

/-- E02 and E03 up to scalar rigidity. The hypotheses h₁ and h₂ are
the truncation and overflow consequences. h₃ is the reweighted loss
from E01. No assertion about a mixed decision is presumed. -/
theorem equal_rigidity {γ k w p j H z ξ E : ℝ} (h : BinaryMinimum γ k)
    (hw : 0.29 < w) (hw' : w < 0.373) (he : 0 ≤ E)
    (hp : p ≤ binary γ k) (hm : j+H = 1-4*p) (hz : EqualPlateau w j H z ξ)
    (h₁ : E ≤ 5*((base w-j)/w)) (h₂ : E ≤ (base w-j)/w + 12*E^2)
    (h₃ : binary γ (1-2*w) - p ≤
      (1+(w/(1-2*w))/2+(w/(1-2*w))^2)*E^2) :
    w = (1-k)/2 ∧ E = 0 ∧ H = 0 ∧ p = binary γ k := by
  let v := (1-k)/2
  have hv : base v = 1-4*binary γ k := by
    rw [h.euler]
    unfold base v
    ring
  have hg : 0.03536 < j+H := by
    have h0 : 0.03536 < base v := h.base_lower
    linarith
  have hh := plateau_bound hw hw' hg hz
  have hw0 : 0 < w := by linarith
  let D := (base w-j)/w
  let m := (base w-base v)/w
  have hd : 0 ≤ D := by unfold D; linarith
  have hd' : D ≤ 1.075*m := by
    have ha : 0 ≤ base w-j := (le_div_iff₀ hw0).mp hd |>.trans' (by simp)
    unfold D m
    field_simp
    linarith
  have hm' : 0 ≤ m := by linarith
  have h₁' : E ≤ 5*1.075*m := by unfold D at hd'; linarith
  have h₂' : E ≤ 1.075*m+12*E^2 := by unfold D at hd'; linarith
  obtain ⟨hwv,hL,hR⟩ := area_bound (v := v) hw0 h.bounds.1 h.bounds.2 hm' rfl he h₁' h₂'
  have ht : 0 < 1-2*w := by linarith
  have hr : 0 ≤ w/(1-2*w) := by positivity
  have heq : v-w = 0 := by
    rcases le_total w 0.35 with hle|hge
    · have hq : w/(1-2*w) ≤ 0.35/0.30 := (div_le_iff₀ ht).mpr (by norm_num; linarith)
      have hc := h.left (1-2*w) (by linarith) (by linarith)
      refine force_zero he hr hq (hL hle) (c := 0.227) (by norm_num) ?_ h₃
      unfold v
      linarith
    · have hq : w/(1-2*w) ≤ 0.373/0.254 := (div_le_iff₀ ht).mpr (by norm_num; linarith)
      have hc := h.right (1-2*w) (by linarith) (by linarith)
      refine force_zero he hr hq (hR hge) (c := 0.307) (by norm_num) ?_ h₃
      unfold v
      linarith
  have heq' : w = v := (sub_eq_zero.mp heq).symm
  have hm0 : m = 0 := by unfold m; rw [heq']; simp
  have hE : E = 0 := by linarith
  have hD : D = 0 := by linarith
  have hj : base w = j := sub_eq_zero.mp ((div_eq_zero_iff.mp hD).resolve_right hw0.ne')
  rw [heq',hv] at hj
  rw [heq',hv] at hh
  exact ⟨heq',hE,by linarith,by linarith⟩

end
end Colouring.Sharp
