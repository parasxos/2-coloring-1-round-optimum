module

public import SharpPlateau
public import Tree

@[expose] public section


/-! Z08 and Z09. Localize both cuts under the two plateau inequalities
of Z07. Only the attained tree value is used as an upper bound. -/

namespace Colouring.Sharp
noncomputable section
open MeasureTheory
open scoped unitInterval

def ratio (q t u : ℝ) := max q u / min t u

private theorem product_bound {q t u κ : ℝ} (ht : 0 < t) (ho : t ≤ q) (hu : 0 < u)
    (hs : q+t+u = 1) (hk : 0.954 < 27*κ) :
    0.954*(ratio q t u + 1/ratio q t u +2)/4 ≤ κ/(q*t*u) := by
  have hq := ht.trans_le ho
  have hR : q/t ≤ ratio q t u := by
    unfold ratio
    apply (div_le_div_iff₀ ht (lt_min ht hu)).mpr
    exact mul_le_mul (le_max_left _ _) (min_le_left _ _) (lt_min ht hu).le (hq.le.trans (le_max_left _ _))
  have he : 1 ≤ ratio q t u := (one_le_div ht |>.mpr ho).trans hR
  obtain ⟨l,hl,hp,hpos⟩ : ∃ l : ℝ, 0 < l ∧
      l*(ratio q t u*l)*(1-l-ratio q t u*l) = q*t*u ∧ 0 < 1-l-ratio q t u*l := by
    unfold ratio
    rcases le_total u t with h|h
    · rw [min_eq_right h,max_eq_left (h.trans ho)]
      refine ⟨u,hu,?_,?_⟩ <;> rw [div_mul_cancel₀ _ hu.ne',show 1-u-q=t by linarith]
      · ring
      · exact ht
    · rw [min_eq_left h]
      rcases le_total q u with h'|h'
      · rw [max_eq_right h']
        refine ⟨t,ht,?_,?_⟩ <;> rw [div_mul_cancel₀ _ ht.ne',show 1-t-u=q by linarith]
        · ring
        · exact hq
      · rw [max_eq_left h']
        refine ⟨t,ht,?_,?_⟩ <;> rw [div_mul_cancel₀ _ ht.ne',show 1-t-q=u by linarith]
        · ring
        · exact hu
  rw [← hp]
  exact plateau_ratio hl he hpos hk

def κ₀ := 1-4*completedIidOptimum (volume : Measure I)

/-- Normalized inputs of Z07, with s=√ρ, E=e/q and D=d/t. -/
structure Plateau (q t u E D s : ℝ) : Prop where
  positive : 0 < t
  order : t ≤ q
  room : 0 < u
  sum : q+t+u=1
  s0 : 0 ≤ s
  s1 : s ≤ 1
  e0 : 0 ≤ E
  d0 : 0 ≤ D
  ed : E+D ≤ 1
  score : κ₀/(q*t*u) ≤ (2-(E+D))*s^2
  tails : κ₀/(q*t*u) ≤ (1-E)*(1-D)*s^2 + (1-s)^2*(1+(E+D)*ratio q t u)
    + (q/t)*E*(1-E) + (t/q)*D*(1-D)

theorem κ₀_lower : 0.03536 < κ₀ := by
  unfold κ₀
  linarith only [Tree.tree_upper_bound,Tree.treeValue_bounds.2]

theorem Plateau.deficit {q t u E D s : ℝ} (h : Plateau q t u E D s) :
    κ₀ ≤ u*((q+t)^2/4-(q*E-t*D-(q-t)/2)^2-(q*E)*(t*D)) - q*t*u*(1-s^2)/10 := by
  have ht := h.positive
  have hq := ht.trans_le h.order
  have hu := h.room
  have hR : q/t ≤ ratio q t u := by
    unfold ratio
    apply (div_le_div_iff₀ ht (lt_min ht hu)).mpr
    exact mul_le_mul (le_max_left _ _) (min_le_left _ _) (lt_min ht hu).le (hq.le.trans (le_max_left _ _))
  have hp := product_bound ht h.order hu h.sum (by linarith [κ₀_lower] : 0.954 < 27*κ₀)
  have he : 1/(q/t)=t/q := by field_simp
  have ht' := h.tails
  rw [← he] at ht'
  have hg := plateau_gap h.s0 h.s1 h.e0 h.d0 h.ed
    ((one_le_div ht).mpr h.order) hR (hp.trans h.score) (hp.trans ht')
  have hm := mul_le_mul_of_nonneg_right hg.le (show 0 ≤ 1-s^2 by nlinarith [h.s0,h.s1])
  have hid : (1-s^2)*((1-s)/(1+s)*(1+(E+D)*ratio q t u)) =
      (1-s)^2*(1+(E+D)*ratio q t u) := by
    have := h.s0
    field_simp
    ring
  have hh : κ₀/(q*t*u) ≤ (1-E)*(1-D)-(1-s^2)/10 +
      (q/t)*E*(1-E)+(t/q)*D*(1-D) := by
    rw [he] at ht'
    linarith only [ht',hm,hid]
  field_simp at hh
  linarith only [hh]

theorem Plateau.localization {q t u E D s : ℝ} (h : Plateau q t u E D s) :
    κ₀ ≤ u*(1-u)^2/4 ∧ u*(1-u)^2/4 ≤ 1/27 ∧
    0.254 < u ∧ u < 0.42 ∧ 0.29 < (q+t)/2 ∧ (q+t)/2 < 0.373 := by
  have ht := h.positive
  have hq := ht.trans_le h.order
  have hu := h.room
  have hs := h.sum
  have hr : κ₀ ≤ u*(1-u)^2/4 := by
    rw [show 1-u=q+t by linarith]
    have he := h.e0
    have hd := h.d0
    linarith only [h.deficit,mul_nonneg hu.le (sq_nonneg (q*E-t*D-(q-t)/2)),
      (show 0 ≤ u*(q*E)*(t*D) by positivity),
      mul_nonneg (show 0 ≤ q*t*u by positivity) (show 0 ≤ 1-s^2 by nlinarith [h.s0,h.s1])]
  have hx : u*(1-u)^2/4 ≤ 1/27 := by
    linarith only [mul_nonneg (sq_nonneg (u-1/3)) (show 0 ≤ 4/3-u by linarith)]
  have hl : 0.254 < u := by
    by_contra! h'
    linarith only [hr,κ₀_lower,h',
      mul_nonneg (show 0 ≤ 1-u by linarith) (sq_nonneg (u-0.254)),
      sq_nonneg (u-0.254)]
  have hh : u < 0.42 := by
    by_contra! h'
    linarith only [hr,κ₀_lower,h',
      mul_nonneg (show 0 ≤ 1-u by linarith) (sq_nonneg (u-0.42)),
      sq_nonneg (u-0.42)]
  exact ⟨hr,hx,hl,hh,by linarith,by linarith⟩

end
end Colouring.Sharp
