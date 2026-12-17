module

public import SharpChildScale

@[expose] public section


/-! W10. The full row and column lengths and their projected
plateau lengths are kept separate until their equality is proved. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
open WeightedLayer
variable {z c f j A B P Q a b L M D : ℝ}

structure Edge (z f j A B P a b L M D : ℝ) : Prop where
  pos : 0<a
  le : a≤L
  start : L≤1-z-j
  cost : (j-M)*(1-z-j-a)≤A
  full : f<a → M=b
  cap : f<a → j<b → a≤P
  excess : D≤b*(max (a-f) 0*(1-z-f-M)-a*(L-f)+B)

structure Project (z f j A B P Q a b L M D : ℝ) : Prop where
  nn : 0≤D
  left : Edge z f j A B P a b L M D
  right : Edge z j f B A Q b a M L D
  shell : Shell z f j A B a b

namespace Project
variable (p:Project z f j A B P Q a b L M D)
include p

theorem flip : Project z j f B A Q P b a M L D := by
  refine ⟨p.nn,p.right,p.left,?_⟩
  intro hb ha
  have hh := p.shell
  unfold Shell at hh
  rw [max_comm f j] at hh
  exact (hh ha hb).trans_eq (add_comm _ _)

lemma upper (ha:f<a) (hb:j<b) : (b-j)*(b+(a-f)-K z f j)≤A := by
  have hh := p.nn.trans p.right.excess
  rw [p.left.full ha,p.right.full hb,max_eq_left (sub_nonneg.mpr hb.le)] at hh
  have he := nonneg_of_mul_nonneg_right hh p.left.pos
  unfold K
  linarith only [he]

lemma tests (ho:f≤j) : Tests z f j A B P Q a b := by
  have hh := p.shell
  unfold Shell at hh
  rw [max_eq_right ho] at hh
  exact ⟨hh,fun ha hb => ⟨p.left.cap ha hb,p.right.cap hb ha⟩,p.upper⟩

lemma choose (h:Side z c f j A B P Q) : (f<a ∧ b≤j) ∨ (j<b ∧ a≤f) :=
  h.dichotomy (p.tests h.order)

lemma loss (ha:f<a) : D≤b*((a-f)*(K z f j+j-a-b)+B) := by
  have hh := p.left.excess
  rw [p.left.full ha,max_eq_left (sub_nonneg.mpr ha.le)] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ p.right.pos.le)
  unfold K
  linarith only [mul_le_mul_of_nonneg_left p.left.le p.left.pos.le]

lemma cost (ha:f<a) : (j-b)*(K z f j-(a-f)) ≤ A := by
  have hh := p.left.cost
  rw [p.left.full ha] at hh
  unfold K
  linarith only [hh]

lemma value (ha:f<a) : (a-f)*(a+b-K z f j-j) ≤ B := by
  have hh := nonneg_of_mul_nonneg_right (p.nn.trans (p.loss ha)) p.right.pos
  linarith only [hh]

#print axioms choose
#print axioms loss
#print axioms value
end Project

theorem project_choice {N h e κ H i:ℝ} (g : Given N z h e κ H i j A B)
    (p : Project z (i-z) j A B (i+h+(B+z*(h+z))/(i-z)) (j+h+z+A/j) a b L M D) :
    (i-z<a ∧ b≤j) ∨ (j<b ∧ a ≤ i-z) := by
  rcases le_total (i-z) j with hs|hs
  · exact p.choose (g.forward hs)
  exact (p.flip.choose (g.reverse hs)).symm

#print axioms project_choice
end Colouring.Continuum.Residual.Localize.Child
