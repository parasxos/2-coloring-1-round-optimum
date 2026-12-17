module

public import StrictCornerLaw

@[expose] public section


/-! W09. The kernel discriminant with an arbitrary bounded test density near the initial class. -/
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
variable {S:Set I} {ρ ν θ:I→ℝ}

lemma discriminant (hh:Measurable h) (ho:Optimal 0 h) (hr:Bounded ρ) (ht:Bounded θ) :
    pair h ρ θ^2≤ pair h ρ ρ*pair h θ θ := by
  unfold pair
  rw [←kernel_quad hh (dir hr),←kernel_quad hh (dir ht),←kernel_polar hh (dir hr) (dir ht)]
  linarith only [(Split.best hh ho).discriminant (event_meas hh) (dir hr) (dir ht)]
lemma pair_nonpos (hh:Measurable h) (ho:Optimal 0 h) (ht:Bounded θ) :
    pair h θ θ≤0 := by
  unfold pair
  rw [←kernel_quad hh (dir ht)]
  linarith only [(Split.best hh ho).quadratic_nonpos (event_meas hh) (dir ht)]

include a b c d hw hu
theorem narrow_discriminant (hr:Law S ρ) (hs:S⊆narrow g l) (hn:Law (initial g l) ν)
    (ht:Law (E₁ l w) θ)
    {ε:ℝ} (he:∀ x∈S,∀ y∈S,toll g l x y≤ε) :
    (Hessian.avg ρ (lowCharge g l))^2≤ε*(-pair h (ν-θ) (ν-θ)) := by
  have hh := c.blocks.meas
  have ho := c.blocks.opt
  have hv := mixed_probability a b c d hw hu hr hs hn he
  obtain ⟨i,hi,hi',hj⟩ := choose_rank hw hv
  have hc : -ε≤pair h (ρ-ν) (ρ-ν) := (hj ⟨hi,hi'⟩).1
  have hu' : pair h (ρ-ν) ν=Hessian.avg θ (signal g h l ρ ν) := by
    conv => lhs;rw [←one_mul (pair _ _ _),←ht.total,←Hessian.avg_const]
    apply integral_congr_ae
    filter_upwards [hv] with i hi
    by_cases h':i∈E₁ l w
    · rw [(hi h').2]
    simp [ht.supp i h']
  have hu₀ := (anchored_bd hh hr.bd).int
  have hu₁ := (anchored_bd hh hn.bd).int
  change pair h (ρ-ν) ν=Hessian.avg θ (fun i=> anchored h ρ i-anchored h ν i-Hessian.avg ρ (lowCharge g l)) at hu'
  erw [Hessian.avg_sub ht.bd (hu₀.sub hu₁) (integrable_const (Hessian.avg ρ (lowCharge g l))),
    Hessian.avg_sub ht.bd hu₀ hu₁,Hessian.avg_const,ht.total,one_mul,
    ←pair_law hh hr.bd ht.bd,←pair_law hh hn.bd ht.bd,
    ←pair_sub_left hh hr.bd hn.bd ht.bd] at hu'
  have hb := discriminant hh ho (hr.bd.sub hn.bd) (hn.bd.sub ht.bd)
  erw [pair_sub_right hh (hr.bd.sub hn.bd) hn.bd ht.bd,hu',sub_right_comm,sub_self,zero_sub,
    neg_sq] at hb
  refine hb.trans ((mul_le_mul_of_nonpos_right hc (pair_nonpos hh ho (hn.bd.sub ht.bd))).trans_eq ?_)
  rw [neg_mul,mul_neg];rfl

#print axioms narrow_discriminant


end Colouring.Continuum.Residual.Arms
