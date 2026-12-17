module

public import StrictAnchorPoint

@[expose] public section


/-! W00. One strict scalar inequality rules out both low widths. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)

open Hessian (Law pair pair_int pair_ge pair_le pair_symm separable pair_sub_left
  pair_sub_right dir kernel_quad kernel_polar)
variable {S T:Set I} {ρ ν θ:I→ℝ}

include a b c
theorem mixed_zero {Q T C F M δ:ℝ}
    (hm:0 < M) (hk:M<K₀ g l) (hl:M≤height g l)
    (hr:M≤height g l*(β g l-height g l-Large.gap g)/(β g l-height g l))
    (hX:0<Q-A₀ g l/K₀ g l) (hY:0<T-B₀ g l/K₀ g l)
    (hx:Q-A₀ g l/K₀ g l≤F) (hy:T-B₀ g l/K₀ g l≤F) (hc:0≤C)
    (hs:A₀ g l+B₀ g l≤δ)
    (hC:C<(Q-A₀ g l/K₀ g l)*(T-B₀ g l/K₀ g l)-δ*F^2/(4*M*(K₀ g l-M)))
    (hb:MixedBound g l Q T C) :
    ∀ᵐ x:I,x∈cradle g l → leftCost g l x=0 ∧ rightCost g l x=0 := by
  filter_upwards [mixed_local a.flat.meas hb,left_range a b c,right_range a b c,
    extra_terms a b c hm hk hl hr] with x hd h₁ h₂ he h
  have hn := (h₁ h.2).1
  have hp := (h₂ h.1).1
  exact Localize.discriminant hm hk hX hY hx hy hc (A_nn a b c) (B_nn a b c) hs hn hp hC
    (reduce_mix hn hp hX hY hc (he h).1 (he h).2 (hd h))

#print axioms mixed_zero


end Colouring.Continuum.Residual.Arms
