module

public import StrictLiftDue

@[expose] public section


/-! W11–W18. Pass from the signed inequality to its discriminant, including singular coefficients. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (Law uniform)
open WeightedLayer (selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

lemma square_law {R V J Q T C:ℝ}
    (h:∀ η:ℝ,η*(-Q*V-T*R+J)-η^2*(V*R+J)≤C) :
    (Q*V+T*R-J)^2≤C*(4*V*R+4*J) := by
  let d:=V*R+J
  let y:=Q*V+T*R-J
  have hh (η:ℝ): -η*y-η^2*d≤C := by unfold y d;linarith only [h η]
  have hc:0≤C:=by simpa using h 0
  have hd:0≤d := by
    by_contra! h'
    have hi:=hh ((C+1)/d)
    have hj:=hh (-((C+1)/d))
    have hu:-(C+1)^2/d ≤ C := by
      have hx:((C+1)/d)^2*d=(C+1)^2/d:=by field_simp
      rw [neg_div,←hx]
      linarith only [hi,hj]
    have hw:=hh 1
    have hf:=hh (-1)
    have hn:0≤C+d:=by linarith only [hw,hf]
    linarith only [(div_le_iff_of_neg h').mp hu,mul_nonneg hc hn,hc]
  by_cases hz:d=0
  · have hy:y=0:=by
      by_contra he
      have hi:=hh (-(C+1)/y)
      rw [hz,mul_zero,sub_zero,neg_div,neg_neg,div_mul_cancel₀ _ he] at hi
      linarith only [hi]
    rw [show 4*V*R+4*J=4*d from by unfold d;ring,hz]
    change y^2≤_
    rw [hy];simp
  have hi:=hh (-(y/(2*d)))
  have he:-( -(y/(2*d)))*y-(-(y/(2*d)))^2*d=y^2/(4*d):=by field_simp;ring
  rw [he,div_le_iff₀ (mul_pos (by norm_num) (lt_of_le_of_ne hd (Ne.symm hz)))] at hi
  rw [show 4*V*R+4*J=4*d from by unfold d;ring]
  exact hi

lemma due_pos (d:State f r) {k g:Rule} {b:ℝ} (hb:ParentBound k g f l r b) :
    0≤due k g f l b := by
  have hn:Law (lens f) (uniform (Iio r)):=by
    exact Hessian.uniform_law measurableSet_Iio (by rw [massIio];exact d.pos)
      (subset_inter (Iio_subset_Iio d.left.le) (Iio_subset_Iio d.right.le))
  simpa [profit] using hb _ hn 0

#print axioms square_law

end Colouring.Continuum.Residual.Arms.Lift
