module

public import SharpLargeApproach

@[expose] public section


/-! A12 §6. A changed window records one effective coordinate.
Overlapping changed windows can only use the same coordinate, which
gives the exact product identity needed for the rank substitution. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

inductive Move (g : Rule) (l r x y z : I) (old new : ℝ) : ℝ → ℝ → ℝ → Prop
  | none (h : new = old) : Move g l r x y z old new old old old
  | prior (hx : x∈Y l r) (hy : y∈Z g r) (hz : z < r)
      (he : lowerCut g < z → exc g y < height g l) :
      Move g l r x y z old new new old old
  | center (hx : x∈J g l) (hy : y∈Y l r) (hz : z∈Z g r) (he : exc g y < height g l) :
      Move g l r x y z old new old new old
  | last (hx : x∈J g l) (hy : y∈J g l) (hz : z∈Y l r)
      (he : height g l ≤ exc g x) (he' : exc g y < height g l) :
      Move g l r x y z old new old old new

variable {g : Rule} {l r x y z w : I} {a b a' b' A B C D E F : ℝ}

lemma Move.single (h : Move g l r x y z a a' A B C) :
    a'-a = (A-a)+(B-a)+(C-a) := by
  cases h with
  | none h => simp [h]
  | _ => ring

lemma Move.double (h : Move g l r x y z a a' A B C) (k : Move g l r y z w b b' D E F) :
    a'*b'-a*b = (A*b-a*b)+(B*D-a*b)+(C*E-a*b)+(a*F-a*b) := by
  cases h with
  | none h =>
      rw [h]
      cases k with
      | none k => rw [k];ring
      | _ => ring
  | prior hx hy hz he =>
      cases k with
      | none k => rw [k];ring
      | prior h => exact (hy.2.not_gt h.1).elim
      | center _ h => exact (hz.not_gt h.1).elim
      | last _ h _ he' => exact ((he h.1).not_ge he').elim
  | center hx hy hz he₀ =>
      cases k with
      | none k => rw [k];ring
      | prior => ring
      | center _ h => exact (hz.2.not_gt h.1).elim
      | last _ _ _ he =>
          exact (he₀.not_ge he).elim
  | last hx hy hz he he' =>
      cases k with
      | none k => rw [k];ring
      | prior _ h => exact (h.2.not_gt hz.1).elim
      | center => ring
      | last _ _ _ h => exact (he'.not_ge h).elim

#print axioms Move.double
end Colouring.Continuum.Large
