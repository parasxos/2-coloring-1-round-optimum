module

public import StrictAnchorMixed

@[expose] public section


/-! W00. Ordered probability comparisons in both orientations for every bounded low density. -/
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

lemma avg_lows (hg:Measurable g) (l:I) (hr:Bounded ρ) :
    Hessian.avg ρ (lowCharge g l)=j₀ g l*Hessian.avg ρ (rightCost g l)+
      i₀ g l*Hessian.avg ρ (leftCost g l) := by
  unfold lowCharge
  rw [Hessian.avg_add hr ((right_bd hg l).int.const_mul _) ((left_bd hg l).int.const_mul _),
    Hessian.avg_smul,Hessian.avg_smul]

include a b c d hw hu
theorem exact_pair (hr:Law S ρ) (hs:S⊆cradle g l) (hn:Law (initial g l) ν) (ht:Law (E₁ l w) θ) :
    let V:=Hessian.avg ρ (rightCost g l)
    let R:=Hessian.avg ρ (leftCost g l)
    let J:=Hessian.avg ρ (extra g l);
    -(2*(V*R+J)) ≤ pair h (ρ-ν) (ρ-ν) ∧
    pair h (ρ-ν) (ν-θ) = -j₀ g l*V-i₀ g l*R+J := by
  intro V R J
  have hh := c.blocks.meas
  have hv := exact_probability a b c d hw hu hr hs hn
  obtain ⟨i,hi,hi',hj⟩ := choose_rank hw hv
  refine ⟨(hj ⟨hi,hi'⟩).1,?_⟩
  have hu' : pair h (ρ-ν) ν-J=Hessian.avg θ (signal g h l ρ ν) := by
    conv => lhs;rw [←one_mul (pair _ _ _-J),←ht.total,←Hessian.avg_const]
    apply integral_congr_ae
    filter_upwards [hv] with i hi
    by_cases h':i∈E₁ l w
    · rw [(hi h').2,show J=Hessian.avg ρ (extra g l) from rfl,add_sub_cancel_right]
    simp [ht.supp i h']
  have hu₀ := (anchored_bd hh hr.bd).int
  have hu₁ := (anchored_bd hh hn.bd).int
  change pair h (ρ-ν) ν-J=Hessian.avg θ (fun i=> anchored h ρ i-anchored h ν i-Hessian.avg ρ (lowCharge g l)) at hu'
  erw [Hessian.avg_sub ht.bd (hu₀.sub hu₁) (integrable_const (Hessian.avg ρ (lowCharge g l))),
    Hessian.avg_sub ht.bd hu₀ hu₁,Hessian.avg_const,ht.total,one_mul,
    ←pair_law hh hr.bd ht.bd,←pair_law hh hn.bd ht.bd,
    ←pair_sub_left hh hr.bd hn.bd ht.bd,avg_lows a.flat.meas l hr.bd] at hu'
  erw [pair_sub_right hh (hr.bd.sub hn.bd) hn.bd ht.bd]
  change pair h (ρ-ν) ν-pair h (ρ-ν) θ = _
  unfold V R
  linarith only [hu']

#print axioms exact_pair


end Colouring.Continuum.Residual.Arms
