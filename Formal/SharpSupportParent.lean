module

public import SharpSupportMean
public import SharpSupportGuest

@[expose] public section


/-! R13. The gain from the new-rank test equals the exchange slack in
the original optimized rule. No independent residual optimum is used. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
namespace Swap
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d:Regime g h l)


def parent (f g h:Rule) (l:I) : Weighted.Parent :=
  ⟨height g l/u g,Large.gap g/u g,(l:ℝ)/u g,bCut f/u g,β g l/u g,
    U g l/(u g)^2,V g l/(u g)^2,rawMass g h l/(u g)^3⟩

lemma parent_N (hu:0<u g) :
    (parent f g h l).N=1/u g := by
  unfold Weighted.Parent.N Weighted.Parent.q Weighted.Parent.t parent
  dsimp only
  rw [show height g l=t g-(l:ℝ) from by
    change 1-(l:ℝ)-(1-t g)=t g-l;ring]
  field_simp
  unfold u
  ring

lemma price_normal (D:Weighted.Parent) :
    D.euler=Euler.exactPrice D.N D.z D.h D.e := by
  unfold Weighted.Parent.euler Euler.exactPrice
  rw [show (D.N-1-D.z)/2-D.h=D.L from by
    unfold Weighted.Parent.N Weighted.Parent.q Weighted.Parent.t;ring]
  rfl

include a b c
theorem euler :
    let D:=parent f g h l
    D.c*(D.U+2*D.z*D.β)=D.euler := by
  dsimp only
  have hp := upos a.term.sel
  rw [price_normal,parent_N hp]
  have hw := Mark.euler_exact a b c
  rw [exact_interface a b c] at hw
  have hh := mul_left_cancel₀ (Mark.gap_p a).ne' (by rw [←mul_assoc, ←mul_assoc (Large.gap g) ((u g)^3)];exact hw :
    Large.gap g*((height g l+Large.gap g)*(U g l+2*Large.gap g*β g l))=
      Large.gap g*((u g)^3*Euler.exactPrice (1/u g) (Large.gap g/u g)
        (height g l/u g) (bCut f/u g)))
  unfold Weighted.Parent.c parent
  dsimp only
  field_simp
  linarith only [hh]

theorem mean :
    let D:=parent f g h l
    D.m-D.z*D.U-D.z^2*D.β=D.adjustedMean := by
  dsimp only
  have hu := upos a.term.sel
  apply mul_left_cancel₀ (pow_pos hu 3).ne'
  rw [← adjusted a b c (regime a b c) (parent f g h l) rfl rfl rfl rfl]
  unfold parent rawMass
  dsimp only
  field_simp

omit a b c in
private lemma exchange_slack (D:Weighted.Parent)
    (hm:D.m-D.z*D.U-D.z^2*D.β=D.adjustedMean)
    (he:D.c*(D.U+2*D.z*D.β)=D.euler) :
    D.slack =
      D.k*D.a^2+D.S-D.z*D.U-D.z^2*D.β+D.z*D.c*(D.a+D.z)-
      (2*D.k*D.a^2-2*D.m+D.c*(D.U+D.W)+D.z*D.c*D.β) := by
  rw [←D.adjust,←hm] at he
  unfold Weighted.Parent.slack Weighted.Parent.A Weighted.Parent.v
    Weighted.Parent.a Weighted.Parent.c at *
  linarith only [he]

theorem slack_identity :
    (u g)^3*(parent f g h l).slack =
      bound f g l-(payoff g h l (guest g l)+bonus g l (guest g l)) := by
  have hu := upos a.term.sel
  rw [exchange_slack _ (mean a b c) (euler a b c),payoff_guest a b c (regime a b c),
    bonus_guest a c,bound,height_id]
  unfold Weighted.Parent.k Weighted.Parent.a Weighted.Parent.c Weighted.Parent.S parent
    price cRank rawMass
  dsimp only
  field_simp

theorem slack (htrial:payoff g h l (guest g l)+bonus g l (guest g l) ≤ bound f g l) :
    0 ≤ (parent f g h l).slack := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos (upos a.term.sel) 3)
  rw [slack_identity a b c]
  exact sub_nonneg.mpr htrial

#print axioms euler
#print axioms mean
#print axioms slack
end Swap
end Colouring.Continuum.Residual.Arms
