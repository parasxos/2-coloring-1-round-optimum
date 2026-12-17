module

public import StrictLiftProfit
public import SharpMatchCaps

@[expose] public section


/-! W11–W18. The transported quadratic keeps the original interface even when evaluated after reversal. -/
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

lemma bill_flip (hf:Measurable f) (r:I) (δ:ℝ) (ν:I→ℝ) :
    bill (flipOuter f) r δ ν=bill f r δ ν := by
  have he:Hessian.m₁ (flipOuter f)=Hessian.m₁ f:=by
    funext x
    rw [m₁,m₁,middle_flip hf,add_comm (face (flipOuter f) x) (face f x)]
    rfl
  rw [bill,bill,he,mat_swap (kernel (flipOuter f) r),
    show (fun p:Pair=>kernel (flipOuter f) r p.swap)=kernel f r from funext (kernel_flip f r)]

lemma initial_law (hp:0<r) : Law (Iio r) (uniform (Iio r)) :=
  Hessian.uniform_law measurableSet_Iio (by rw [massIio];exact hp) (subset_refl _)

def oriented (k:Rule) (rev:Bool) := if rev then flipOuter k else k

def expense (f g:Rule) (l:I) (τ μ R:ℝ) :=
  let N:=1/u g
  let A:=Strip.L g l
  let z:=Large.gap g
  let e:=bCut f
  let Q:=Cubic.Q N (z/u g) (e/u g)
  cost N (u g) z A e (β g l) (U g l) Q τ μ 1 (A*R)

include a b c
theorem state_at (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    State (residual g l) r := by
  have ht:=Swap.transport_at a b c hp hr
  have he:=Swap.parameters a b c
  have hd : 0<Swap.dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  obtain ⟨hl,hu,_⟩:=Swap.shifted a b c hr
  exact ⟨ht.meas,ht.alt,ht.response,ht.pin,ht.pin',hp,
    show (r:ℝ)<q (residual g l) from sub_pos.mp (pos_of_mul_pos_right (hu.trans_gt he.jp) hd.le),
    show (r:ℝ)<t (residual g l) from sub_pos.mp
      (pos_of_mul_pos_right (hl.trans_gt (by linarith only [he.fmin])) hd.le)⟩

theorem state_data (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    {k:Rule} (hk:k=residual g l ∨ k=flipOuter (residual g l)) :
    State k r ∧ WeightedLayer.Stable k r ∧ Cap k r ∧ Cap (flipOuter k) r := by
  have d:=state_at a b c hp hr
  have o:=Swap.Lifting.stable a b c hr
  obtain ⟨hx,hy⟩:=Swap.rise_caps a b c hp hr
  rcases hk with rfl|rfl
  · exact ⟨d,o,hx,hy⟩
  exact ⟨d.flip,Swap.rev_stable d.meas d.alt o,hy,hx⟩

theorem signed (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    {k:Rule} (hk:k=residual g l ∨ k=flipOuter (residual g l))
    (ht:Law H θ) (hi:Ceiling (residual g l) H)
    (hu:Law S ρ) (hs:S⊆lens k) (τ η μ:ℝ) :
    Strip.L g l^2*bill k r 2 (blend (uniform (Iio r)) ρ θ (τ+1-η) η)+
    expense f g l τ μ (η*shift (residual g l) ρ)≤0 := by
  have d:=state_at a b c hp hr
  have hx:S⊆Iio (lowerCut (residual g l)) := by
    rcases hk with rfl|rfl
    · exact hs.trans inter_subset_left
    exact hs.trans inter_subset_right
  have hh:=test a b c (prepare d (initial_law hp) hu hx ht hi τ η) hr μ
  rcases hk with rfl|rfl
  · exact hh
  rw [bill_flip d.meas]
  exact hh

#print axioms state_data
#print axioms signed

end Colouring.Continuum.Residual.Arms.Lift
