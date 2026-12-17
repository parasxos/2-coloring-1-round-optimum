module

public import StrictLiftShort
public import SharpLiftVirtual
public import StrictAnchorFinal

@[expose] public section


/-! W11–W18. The full two-sided price bound, including the original incoming cost after reversal. -/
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

def ParentBound (f g k:Rule) (l r:I) (b:ℝ) :=
  ∀ ρ:I→ℝ,Law (lens k) ρ→∀ η:ℝ,
    Strip.L g l^2*profit k r ρ b η≤due f g k l b

lemma high_interval (d:State f r) (hc:Cap f r) (hq:q f+t f<1) (hw:w<1) :
    ∃ v:I,v<1 ∧ w≤v ∧ Ceiling f (Ioo v 1) := by
  let z:I:=⟨1+(r:ℝ)-t f,by linarith only [r.2.1,show t f≤1 from (lowerCut _).2.2],
    by linarith only [show (r:ℝ)<t f from d.right]⟩
  have hz: z<1 := show 1+(r:ℝ)-t f<1 by linarith only [show (r:ℝ)<t f from d.right]
  have hq':lowerCut f<z := show q f<1+(r:ℝ)-t f by linarith only [hq,r.2.1]
  refine ⟨max w z,max_lt hw hz,le_max_left ..,fun _ hy=>
    (hq'.trans_le (le_max_right ..)).trans hy.1,?_⟩
  filter_upwards [hc.bound] with x hx h y hy
  exact ((show upperTrace f x≤z from hx h).trans (le_max_right ..)).trans_lt hy.1

variable {k:Rule} {b':ℝ}
include a b c
theorem perturbed_bound (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hk:k=residual g l ∨ k=flipOuter (residual g l))
    (ht:Law H θ) (hi:Ceiling (residual g l) H) (he:Forcing k r H b' ε)
    (hu:Law (lens k) ρ) (η:ℝ) :
    Strip.L g l^2*profit k r ρ b' η ≤ due f g k l b'+(Strip.L g l^2*spread η)*ε := by
  obtain ⟨d,o,hc,hc'⟩:=state_data a b c hp hr hk
  have hv:=profit_bound d o hc hc' ht he hu (subset_refl _) (initial_law hp) η
  have hs:=signed a b c hp hr hk ht hi hu (subset_refl _) 0 η 0
  have hh:=price_top a c hr k b' (η*shift (residual g l) ρ)
  have hl:=mul_le_mul_of_nonneg_left hv (sq_nonneg (Strip.L g l))
  linear_combination hl + hs - hh

theorem actual_bound (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hk:k=residual g l ∨ k=flipOuter (residual g l))
    (h:Swap.Ready k r) (he:plateauRank k=lowerCut k) :
    ParentBound f g k l r (plateauLength (flipOuter k)) := by
  intro ρ hu η
  simpa only [mul_zero,add_zero] using perturbed_bound a b c hp hr hk
    (top_law h) (cover h hk) (actual_exact h he) hu η

#print axioms actual_bound

end Colouring.Continuum.Residual.Arms.Lift
