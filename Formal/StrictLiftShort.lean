module

public import StrictLiftCombined
public import StrictAnchorLocal

@[expose] public section


/-! W11–W18. A single positive transfer detects any nonzero average rise, in either orientation. -/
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

lemma one_trial {X Y V R A E:ℝ} (hx:0<X) (hy:0<Y)
    (hv:0≤V) (hr:0≤R) (he:E<A^2*X*Y)
    (ht:∀ η:ℝ,0≤η→A^2*(η*(X*V+Y*R)-η^2*(V*R))≤E) :
    R=0 ∧ V=0 := by
  constructor
  · by_contra hn
    have hh:=ht (X/R) (div_nonneg hx.le hr)
    refine he.not_ge (le_trans (le_of_eq ?_) hh)
    field_simp;ring
  by_contra hn
  have hh:=ht (Y/V) (div_nonneg hy.le hv)
  refine he.not_ge (le_trans (le_of_eq ?_) hh)
  field_simp;ring

def ShortFlat (f:Rule) (r:I):Prop :=
  ∀ᵐ x:I,x∈short f r → WeightedLayer.rise f x=0 ∧ WeightedLayer.rise (flipOuter f) x=0

lemma shift_zero (ha:Alternating f) (hs:MeasurableSet S)
    (he:∀ ρ:I→ℝ,Law S ρ→ shift f ρ=0 ∧ shift (flipOuter f) ρ=0) :
    ∀ᵐ x:I,x∈S→WeightedLayer.rise f x=0 ∧ WeightedLayer.rise (flipOuter f) x=0 := by
  let U:= {z:ℝ×ℝ×ℝ|z.1=0 ∧ z.2.1=0}
  have hu:IsClosed U:=(isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  exact law_localize (rise_bd ha) (rise_bd (flipOuter_alt ha)) (Bounded.const 0) hs hu he

include a b c
theorem short_flat (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    {rev:Bool} (z:Swap.Test f g (oriented (residual g l) rev) l r rev P) :
    ShortFlat (oriented (residual g l) rev) r := by
  apply shift_zero z.ready.fit.alt (short_meas ..)
  intro ρ hρ
  exact one_trial z.positive.1 z.positive.2 (shift_pos (flipOuter_alt z.ready.fit.alt) hρ)
    (shift_pos z.ready.fit.alt hρ) z.discrim (fun _ he=>combined a b c hp hr z hρ he)

theorem short_forward (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:Swap.forwardCaps g l) (d:Swap.Ready (residual g l) r) :
    ShortFlat (residual g l) r :=
  short_flat a b c hp hr (rev:=false) (Swap.forward_test a b c hp hr v d)

theorem short_reverse (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:Swap.reverseCaps g l) (d:Swap.Ready (flipOuter (residual g l)) r) :
    ShortFlat (flipOuter (residual g l)) r :=
  short_flat a b c hp hr (rev:=true) (Swap.reverse_test a b c hp hr v d)

#print axioms short_flat
#print axioms short_forward
#print axioms short_reverse

end Colouring.Continuum.Residual.Arms.Lift
