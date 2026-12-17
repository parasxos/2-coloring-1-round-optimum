module

public import StrictMatchingFactor

@[expose] public section

/-!
The six low-p intervals and four upper bounds for the shell term on each.
-/
namespace Colouring.Matching
noncomputable section

def Column (t g w f limit b : ℝ) : Prop :=
  0.011*t^2*(0.22-w) + min (0.23*t) limit ^ 2 * max (b-g/32) 0 < f

def Row (s t v g w f : ℝ) : Prop :=
  1.45 ≤ s ∧ t ≤ 3.1 ∧ s < t ∧ test s t ∧
  v ≤ 8*(0.104*s)*(1-0.104*s) ∧
  0 < 0.582*s^2+2+v-8*0.30 ∧
  (v-2*0.30)^2 ≤ (0.582*s^2+2+v-8*0.30)*(v-g) ∧
  w ≤ ((0.77*s-1)/2)^2/2 + 0.104*s*((0.77*s-1)/2) ∧ w ≤ 0.22 ∧
  f ≤ 0.00216*(3-0.65/s-1/s^2)*min (distance s) (distance t) ∧
  Column t g w f 0.36 0.05625 ∧ Column t g w f 0.42 0.0525 ∧
  Column t g w f 0.50 0.048 ∧ Column t g w f 0.725 0.043

variable {s p t d H r y ρ v g w f : ℝ}

theorem rowEstimate (h : Inputs p d H r y ρ) (hs : s ≤ p) (ht : p ≤ t)
    (e : Row s t v g w f) : 0 < Shell p d H r y ρ := by
  obtain ⟨hl,hu,hst,etest,hv,hD,hg,hw,hw',hf,c₁,c₂,c₃,c₄⟩ := e
  have hp : 0 ≤ p := by linarith
  have hd : 0 ≤ d := by linarith [h.dl]
  have eg := gBound h hl hs hv hD hg
  have ew := wBound h hl hs hw
  have ef : f ≤ F p ρ := by
    have u := distanceMin hl hu hst hs ht etest
    have m := mul_nonneg (by norm_num : (0:ℝ) ≤ 0.00216) (fFactor h hl hs).1
    exact hf.trans ((mul_le_mul_of_nonneg_left u m).trans (fBound h hl hs (ht.trans hu)))
  have er : r*(C d-W p d H) ≤ 0.011*t^2*(0.22-w) := by
    have rt : r ≤ 0.011*t^2 :=
      h.ru.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ht 2) (by norm_num))
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (cBound h) ew) h.rl).trans
      (mul_le_mul_of_nonneg_right rt (sub_nonneg.mpr hw'))
  have u := blended h (by norm_num : (0:ℝ) ≤ 0.30) h.dl (by norm_num : (0:ℝ) ≤ 2/5)
  have col (limit b : ℝ) (hd' : d ≤ limit) (hb : B d ≤ b*d^2) (hc : Column t g w f limit b) :
      0 < Shell p d H r y ρ := by
    have el : d ≤ min (0.23*t) limit := le_min (by linarith [h.dp]) hd'
    have em := (mul_le_mul_of_nonneg_left (le_max_left (b-g/32) 0) (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd el 2) (le_max_right _ _))
    unfold Column at hc
    linarith only [hc,em,hb,u,er,ef,mul_le_mul_of_nonneg_left eg (sq_nonneg d)]
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bBounds h
  rcases le_total d 0.36 with e|e
  · exact col _ _ e b₁ c₁
  rcases le_total d 0.42 with e'|e'
  · exact col _ _ e' (b₂ e) c₂
  rcases le_total d 0.50 with e''|e''
  · exact col _ _ e'' (b₃ e') c₃
  exact col _ _ h.du (b₄ e'') c₄

private theorem row1 : Row 1.45 1.8 1.02 0.92 0 0.0134 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

private theorem row2 : Row 1.8 2.1 1.21 1.07 0 0.0171 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

private theorem row3 : Row 2.1 2.4 1.36 1.19 0.114 0.0123 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

private theorem row4 : Row 2.4 2.6 1.49 1.3 0.195 0.0079 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

private theorem row5 : Row 2.6 2.7 1.57 1.37 0.22 0.0056 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

private theorem row6 : Row 2.7 2.90 1.6 1.41 0.22 0.00167 := by
  norm_num [Row, test, rem₄, distance, Column, min_def, max_def]

theorem low (h : Inputs p d H r y ρ) (hp : p ≤ 2.90) : 0 < Shell p d H r y ρ := by
  rcases le_total p 1.8 with a|a
  · exact rowEstimate h h.pl a row1
  rcases le_total p 2.1 with b|b
  · exact rowEstimate h a b row2
  rcases le_total p 2.4 with c|c
  · exact rowEstimate h b c row3
  rcases le_total p 2.6 with e|e
  · exact rowEstimate h c e row4
  rcases le_total p 2.7 with u|u
  · exact rowEstimate h e u row5
  exact rowEstimate h u hp row6

#print axioms low
end
end Colouring.Matching
