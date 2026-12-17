module

public import StrictLiftJointSign

@[expose] public section


/-! W11–W18. The sign and the original premium determine which child coefficient receives the additional price. -/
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

lemma align (k:Rule) (rev:Bool) :
    oriented k rev=k ∨ oriented k rev=flipOuter k := by cases rev <;> simp [oriented]

lemma scaled_cost (hp:0<Strip.L g l) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Large.gap g+2/5*(Strip.L g l-u g+Large.gap g)=
      Strip.L g l*(Large.gap g/Strip.L g l+0.4*(r:ℝ)) := by
  rw [←width_split hr,mul_add,mul_div_cancel₀ _ hp.ne'];ring

lemma scaled_shift (g:Rule) (l r:I) (rev:Bool) (ρ:I→ℝ) (P:ℝ) :
    let k:=oriented (residual g l) rev
    Swap.testX g k l r rev*shift (flipOuter k) ρ+Swap.testY g k l r rev P*shift k ρ=
      (LeftPrice k r*shift (flipOuter k) ρ+RightPrice k r P*shift k ρ)+
        (Large.gap g/Strip.L g l+0.4*(r:ℝ))*shift (residual g l) ρ := by
  intro k
  unfold Swap.testX Swap.testY LeftPrice RightPrice
  cases rev <;> simp only [k,oriented,Bool.false_eq_true,ite_false,ite_true,show ∀ f:Rule,flipOuter (flipOuter f)=f from fun _=>rfl] <;> ring

include a b c
theorem room (_hr:Strip.L g l*(r:ℝ)=cRank g l)
    {k:Rule} (hk:k=residual g l ∨ k=flipOuter (residual g l)) :
    0<1+(r:ℝ)-q k-t k := by
  have hh:=Swap.cut_sum a b c
  have he : q k+t k<1 := by
    rcases hk with rfl|rfl
    · exact hh
    rw [add_comm];exact hh
  linarith only [he,r.2.1]

set_option maxHeartbeats 600000 in
theorem combined (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    {rev:Bool} (z:Swap.Test f g (oriented (residual g l) rev) l r rev P)
    (hu:Law (short (oriented (residual g l) rev) r) ρ) (hη:0≤η) :
    let k:=oriented (residual g l) rev
    Strip.L g l^2*(η*(Swap.testX g k l r rev*shift (flipOuter k) ρ+
      Swap.testY g k l r rev P*shift k ρ)-η^2*(shift (flipOuter k) ρ*shift k ρ)) ≤
      jointCost f g k l := by
  intro k
  have hk:=align (residual g l) rev
  have ht:=top_law z.ready
  have hs:=short_lens z.ready
  have hw:=cover z.ready hk
  obtain ⟨d,o,hc,hc'⟩:=state_data a b c hp hr hk
  have hh:=joint_bound d o hc hc' (room a b c hr hk) z.ready z.gap z.width ht hu (initial_law hp) hη
  have hi:=signed a b c hp hr hk ht hw hu hs 1 (-η) (2/5)
  have he:=price_joint a c hr k (-η*shift (residual g l) ρ)
  rw [scaled_cost (sub_pos.mpr (child_gap a c.blocks).1) hr] at he
  have hl:=mul_le_mul_of_nonneg_left hh (sq_nonneg (Strip.L g l))
  dsimp only [k] at *
  rw [scaled_shift g l r rev ρ P]
  linear_combination hl + hi - he

#print axioms combined

end Colouring.Continuum.Residual.Arms.Lift
