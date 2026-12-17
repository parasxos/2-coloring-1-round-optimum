module

public import StrictLiftSign

@[expose] public section


/-! W11–W18. Full initial flatness in both orientations and a positive undisplaced forward terminal. -/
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
theorem low_forward (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:Swap.forwardCaps g l) (d:Swap.Ready (residual g l) r) :
    α g l<β g l ∧ B₀ g l=0 ∧ FlatJoint g l ∧ plateauRank (residual g l)=lowerCut (residual g l) := by
  have hs:=short_forward a b c hp hr v d
  have ht:=Swap.no_large_b a b c hp hr (state_at a b c hp hr) v d hs
  have he:=d.undisplaced ht (hs.mono fun _ hx h=>(hx h).1)
  have hu:=actual_bound a b c hp hr (.inl rfl) d he
  have hb:0<plateauLength (flipOuter (residual g l)):=sub_pos.mpr d.fit.top
  have hi:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  obtain ⟨hl,hh,hj⟩:=positive_flat a b c (mul_pos hi hb)
    (sign_forward a b c hp hr d he) (test_positive a b c hp hr _ hu)
  exact ⟨hl,hh,hj,he⟩

theorem low_reverse (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:Swap.reverseCaps g l) (d:Swap.Ready (flipOuter (residual g l)) r) :
    β g l<α g l ∧ A₀ g l=0 ∧ FlatJoint g l := by
  have hs:=short_reverse a b c hp hr v d
  have ht:=Swap.no_large_b_flip a b c hp hr v
  have he:=d.undisplaced ht (hs.mono fun _ hx h=>(hx h).1)
  have hu:=actual_bound a b c hp hr (.inr rfl) d he
  have hb:0<plateauLength (residual g l):=sub_pos.mpr d.fit.top
  have hi:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  exact negative_flat a b c (mul_pos hi hb) (sign_reverse a b c hp hr d he)
    (test_negative a b c hp hr _ hu)

theorem to_joint (hr:Strip.L g l*(r:ℝ)=cRank g l) (hj:FlatJoint g l) :
    Swap.JointFlat (residual g l) := by
  have h:=(child_gap a c.blocks).1
  have hp:0<Strip.L g l:=sub_pos.mpr h
  filter_upwards [ι_mem h,ι_ae h hj,rise_axis a b c (regime a b c) hr] with x hx hh he h₁ h₂
  obtain ⟨hu,hv⟩:=hh ((lens_map a b c hx).mpr ⟨h₁,h₂⟩)
  exact ⟨(mul_eq_zero.mp ((he.1 h₁).symm.trans hu)).resolve_left hp.ne',
    (mul_eq_zero.mp ((he.2 h₂).symm.trans hv)).resolve_left hp.ne'⟩

theorem first_flat (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) : Swap.JointFlat (residual g l) := by
  apply to_joint a b c hr
  rcases Swap.ready a b c hp hr hn with ⟨v,d⟩|⟨v,d⟩
  · exact (low_forward a b c hp hr v d).2.2.1
  exact (low_reverse a b c hp hr v d).2.2

theorem forward_only (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Swap.forwardCaps g l ∧ Swap.Ready (residual g l) r ∧
    Swap.JointFlat (residual g l) ∧ plateauRank (residual g l)=lowerCut (residual g l) := by
  rcases Swap.ready a b c hp hr (no_null_top a b c hp hr) with ⟨v,d⟩|⟨v,d⟩
  · obtain ⟨_,_,hj,he⟩:=low_forward a b c hp hr v d
    exact ⟨v,d,to_joint a b c hr hj,he⟩
  obtain ⟨ht,_,hj⟩:=low_reverse a b c hp hr v d
  have he:=Swap.match_order a b c hp hr (to_joint a b c hr hj)
  have hh:=mul_lt_mul_of_pos_left he (show 0<Strip.L g l from sub_pos.mpr (child_gap a c.blocks).1)
  rw [(Swap.cuts a b c (regime a b c)).1,(Swap.cuts a b c (regime a b c)).2] at hh
  exact (ht.not_gt hh).elim

#print axioms first_flat
#print axioms forward_only

end Colouring.Continuum.Residual.Arms.Lift
