module

public import StrictPlateau
public import SharpAssembly

@[expose] public section


/-! E02. The sharper plateau estimate at equal cuts follows already
from the total score estimate when its overflow coefficient is q/u. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Selected
open ZPlateau

variable {f : Rule}

lemma equal_range (h : Selected f) (ht : t f = q f) :
    0.29 < q f ∧ q f < 0.373 ∧ 0.254 < u f ∧ u f < 0.42 := by
  obtain ⟨_,_,l,r,x,y⟩ := h.cuts
  exact ⟨by linarith,by linarith,l,r⟩

lemma equal_room (ht : t f = q f) : u f = 1-2*q f := by
  unfold u
  rw [ht]
  ring

lemma equal_scale (ht : t f = q f) : scale f = Sharp.base (q f) := by
  rw [scale,ht,equal_room ht,Sharp.base,pow_two]

lemma equal_mass (h : Selected f) (ht : t f = q f) :
    j f = Sharp.base (q f)*(s f)^2 := by
  rw [← equal_scale ht,(ZPlateau.shape h).2.2.2.2.2.2]

private lemma correction_aux {E D s R : ℝ} (he : 0 ≤ E) (hd : 0 ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1-E)*(1-D)*s^2+(1-s)^2*(1+(E+D)*R)+E*(1-E)+D*(1-D) ≤
      s^2+(-(E+D)^2/4+2*(E+D)*(1-s)+(1+R*(E+D))*(1-s)^2) := by
  linarith only [sq_nonneg (E-D),mul_nonneg (add_nonneg he hd) (sq_nonneg (1-s)),
    mul_nonneg (mul_nonneg he hd) (show 0 ≤ 1-s^2 by nlinarith)]

theorem correction (h : Selected f) (ht : t f = q f) :
    H f ≤ Sharp.base (q f)*(-(E f+D f)^2/4+2*(E f+D f)*(1-s f)+
      (1+q f/(1-2*q f)*(E f+D f))*(1-s f)^2) := by
  have hh := h.plateau
  have v := upper h (R:=q f/u f) (mul_div_cancel₀ _ (upos h).ne').symm.le
  rw [ht,div_self (qpos h).ne',one_mul,one_mul] at v
  have c := v.trans (correction_aux hh.e0 hh.d0 hh.s0 hh.s1)
  rw [div_le_iff₀ (spos h),equal_room ht,equal_scale ht] at c
  linarith only [h.identity,h.equal_mass ht,c]

theorem equal_plateau (h : Selected f) (ht : t f = q f) :
    Sharp.EqualPlateau (q f) (j f) (H f) (1-s f) (E f+D f) := by
  have p := h.plateau
  refine ⟨sub_nonneg.mpr p.s1,sub_le_self _ p.s0,add_nonneg p.e0 p.d0,
    by rw [sub_sub_cancel,h.equal_mass ht],?_,?_,h.correction ht⟩
  · have c := h.deficit
    rw [ht,equal_scale ht] at c
    have hc : u f*((q f+q f)^2/4) = Sharp.base (q f) := by
      rw [equal_room ht,Sharp.base]; ring
    have h₀ : 0 ≤ e f*d f := mul_nonneg (tailWidth_box _ _).1 (tailWidth_box _ _).1
    linarith only [hc,c,h.identity,mul_nonneg (upos h).le h₀,
      mul_nonneg (upos h).le (sq_nonneg (e f-d f-(q f-q f)/2))]
  · have x := (div_le_iff₀ (spos h)).mp (score_bound h).2
    rw [h.identity,← (ZPlateau.shape h).2.2.2.2.2.2]
    linarith only [x]

theorem equal_H (h : Selected f) (ht : t f = q f) :
    H f ≤ 0.069*(Sharp.base (q f)-j f) :=
  Sharp.plateau_bound (h.equal_range ht).1 (h.equal_range ht).2.1
    (h.identity.trans_gt Sharp.κ₀_lower) (h.equal_plateau ht)

#print axioms equal_H
end Colouring.Continuum.Selected
