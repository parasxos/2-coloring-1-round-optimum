module

public import StrictLiftDiscriminant

@[expose] public section


/-! W11–W18. The full raw discriminant follows in both orientations. Null upper plateaus are impossible. -/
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

include a b c
theorem test_positive (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (x:ℝ) (hb:ParentBound f g (residual g l) l r x) :
    positive_test f g l (Strip.L g l*x) := by
  have hd:=due_forward a b c hp hr x
  have d:=state_at a b c hp hr
  refine ⟨(due_pos d hb).trans_eq hd,?_⟩
  intro ρ hu
  obtain ⟨hl,hh,hj⟩:=charges_at a b c hr hu
  obtain ⟨h₁,h₂⟩:=Swap.cuts a b c (regime a b c)
  apply square_law
  intro η
  refine le_trans (le_of_eq ?_) ((hb _ (child_density a b c hu) η).trans_eq hd)
  rw [hl,hh,hj,←h₁,←h₂]
  unfold profit
  dsimp only
  ring

theorem test_negative (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (x:ℝ) (hb:ParentBound f g (flipOuter (residual g l)) l r x) :
    negative_test f g l (Strip.L g l*x) := by
  have hd:=due_reverse a b c hp hr x
  have d:=(state_at a b c hp hr).flip
  refine ⟨(due_pos d hb).trans_eq hd,?_⟩
  intro ρ hu
  have he:lens (flipOuter (residual g l))=lens (residual g l) := by rw [lens,lens,inter_comm];rfl
  have hc:=child_density a b c hu
  rw [←he] at hc
  obtain ⟨hl,hh,hj⟩:=charges_at a b c hr hu
  obtain ⟨h₁,h₂⟩:=Swap.cuts a b c (regime a b c)
  apply square_law
  intro η
  refine le_trans (le_of_eq ?_) ((hb _ hc η).trans_eq hd)
  rw [hl,hh,hj,←h₁,←h₂]
  unfold profit
  simp only [show ∀ f:Rule,flipOuter (flipOuter f)=f from fun _=>rfl,
    show ∀ f:Rule,t (flipOuter f)=q f from fun _=>rfl,show q (flipOuter (residual g l))=t (residual g l) from rfl]
  ring

theorem no_null_top (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    volume (Action.hiC (residual g l))≠0 := by
  intro hn
  have hx:=test_positive a b c hp hr 0 (null_bound a b c hp hr hn)
  rw [mul_zero] at hx
  exact null_excluded a b c hn hx

#print axioms no_null_top
#print axioms test_positive
#print axioms test_negative

end Colouring.Continuum.Residual.Arms.Lift
