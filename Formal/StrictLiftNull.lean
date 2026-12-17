module

public import StrictLiftForcing

@[expose] public section


/-! W11–W18. Virtual endpoint laws give the same cost as a zero-width terminal class. -/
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

lemma limit_cost {x y C:ℝ} (he:∀ ε:ℝ,0<ε→x≤y+C*ε) : x≤y := by
  have hh:Tendsto (fun ε:ℝ=>y+C*ε) (𝓝[>]0) (𝓝 (y+C*0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
  have hu:=ge_of_tendsto hh (show ∀ᶠ ε:ℝ in 𝓝[>]0,x≤y+C*ε from by filter_upwards [self_mem_nhdsWithin] with ε hε;exact he ε hε)
  simpa using hu

include a b c
theorem null_bound (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))=0) :
    ParentBound f g (residual g l) l r 0 := by
  have d:=state_at a b c hp hr
  obtain ⟨_,_,ho,ho'⟩:=Swap.null_axes a b c hn
  obtain ⟨hc,hc'⟩:=Swap.rise_caps a b c hp hr
  have hi:∀ᵐ p:Pair,threshold (residual g l) p≠1 := by rw [ae_iff];simpa [Action.hiC] using hn
  intro ρ hu η
  apply limit_cost (C:=Strip.L g l^2*spread η)
  intro ε he
  obtain ⟨w,hw,hv⟩:=virtual d ho ho' hi (Swap.high_test a b c hr) (Swap.high_reverse a b c hr) hc hc' he
  obtain ⟨v,hv',hle,hw'⟩:=high_interval d hc (Swap.cut_sum a b c) hw
  have h₀:Forcing (residual g l) r (Ioo v 1) 0 ε := by
    have hs:Ioo v 1⊆Ioo w 1:=Ioo_subset_Ioo hle le_rfl
    filter_upwards [hv] with p hh hy
    refine ⟨fun hx=>(hh (hs hy)).1 (hs hx),?_⟩
    simpa only [tip,neg_zero,sub_zero] using (hh (hs hy)).2
  exact perturbed_bound a b c hp hr (.inl rfl)
    (Hessian.interval_law hv' (subset_refl _)) hw' h₀ hu η

#print axioms null_bound

end Colouring.Continuum.Residual.Arms.Lift
