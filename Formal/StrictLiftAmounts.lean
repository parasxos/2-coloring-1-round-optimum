module

public import StrictLiftCovariance

@[expose] public section


/-! W11–W18. Averages over the shared low region transform linearly, and trace areas quadratically. -/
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
theorem charges_at (hr:Strip.L g l*(r:ℝ)=cRank g l) (hu:Law (cradle g l) ρ) :
    let k:=residual g l
    let A:=Strip.L g l
    let μ:=density g l ρ
    Hessian.avg ρ (leftCost g l)=A*shift k μ ∧
    Hessian.avg ρ (rightCost g l)=A*shift (flipOuter k) μ ∧
    Hessian.avg ρ (extra g l)=A^2*(bonus k r μ+bonus (flipOuter k) r μ) := by
  intro k A μ
  have h:=(child_gap a c.blocks).1
  have hm:=rise_axis a b c (regime a b c) hr
  have ha:=residual_alt h a.flat.alt
  have hh:=child_density a b c hu
  refine ⟨avg_rescale h hu (left_bd a.flat.meas _) A ?_,
    avg_rescale h hu (right_bd a.flat.meas _) A ?_,?_⟩
  · filter_upwards [hm] with x hx h'
    exact hx.1 ((lens_map a b c h'.1.1).mp h').1
  · filter_upwards [hm] with x hx h'
    exact hx.2 ((lens_map a b c h'.1.1).mp h').2
  rw [avg_rescale h hu (extra_bd a.flat.meas _) (D:=fun x=>gift k r x+gift (flipOuter k) r x)
    (A^2) (scaled_bonus a b c hr),Hessian.avg_add hh.bd (gift_bd ha r).int (gift_bd (flipOuter_alt ha) r).int]
  rfl

theorem areas_at (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    A₀ g l=Strip.L g l^2*WeightedLayer.total (residual g l) ∧
    B₀ g l=Strip.L g l^2*WeightedLayer.total (flipOuter (residual g l)) := by
  have hs:=state_at a b c hp hr
  obtain ⟨hh,hj⟩:=Swap.areas a b c (regime a b c)
  obtain ⟨hk,hl⟩:=Swap.cuts a b c (regime a b c)
  rw [←show full (residual g l)=volume.real (WeightedLayer.selected (residual g l)) from rfl,full_eq hs] at hh
  rw [←show full (flipOuter (residual g l))=volume.real (WeightedLayer.selected (flipOuter (residual g l))) from rfl,full_eq hs.flip] at hj
  constructor
  · rw [U,show cols g l=Strip.L g l-β g l by unfold β;ring,←hk] at hh
    linarith only [hh]
  rw [V,show rows g l=Strip.L g l-α g l by unfold α;ring,←hl] at hj
  unfold t at hj
  linarith only [hj]

#print axioms charges_at
#print axioms areas_at

end Colouring.Continuum.Residual.Arms.Lift
