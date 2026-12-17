module

public import StrictLiftDiagonal

@[expose] public section


/-! W11–W18. Propagate the small discrepancy on a terminal interval through arbitrary lower shifts. -/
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

def tip (f:Rule) (A B C:ℝ) (x:I):=C-A*WeightedLayer.rise (flipOuter f) x-B*WeightedLayer.rise f x
def fixed (f:Rule) (r:I) (ρ:I→ℝ) (b P:ℝ) :=
  mix f r-((r:ℝ)-b)*shift (flipOuter f) ρ-((r:ℝ)-P)*shift f ρ

lemma tip_bd (ha:Alternating f) (A B C:ℝ) : Bounded (tip f A B C) :=
  ((Bounded.const C).sub ((Bounded.const A).mul (rise_bd (flipOuter_alt ha)))).sub
    ((Bounded.const B).mul (rise_bd ha))

lemma tip_eq (hr:Law S ρ) (ha:Alternating f) (A B C:ℝ) :
    Hessian.avg ρ (tip f A B C)=C-A*shift (flipOuter f) ρ-B*shift f ρ := by
  have he:=(rise_bd (flipOuter_alt ha)).int.const_mul A
  have hu:=(rise_bd ha).int.const_mul B
  unfold tip
  erw [Hessian.avg_sub hr.bd ((integrable_const _).sub he) hu,
    Hessian.avg_sub hr.bd (integrable_const _) he,Hessian.avg_const,hr.total,
    Hessian.avg_smul,Hessian.avg_smul];rw [one_mul];rfl

lemma self_bd (hf:Measurable f) (r:I) : Bounded (self f r) :=
  (kernel_bd hf r).add (((Bounded.const 2).mul (Hessian.m₁_bd hf)).comp measurable_fst)

lemma bridge_bd (hf:Measurable f) (r:I) : Bounded (bridge f r) :=
  ((kernel_bd hf r).add ((kernel_bd hf r).comp measurable_swap)).add
    (((Bounded.const 2).mul (Hessian.m₁_bd hf)).comp measurable_fst)

lemma mat_close (d:State f r) (hr:Law S ρ) (ht:Law H θ) {b:ℝ}
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈H→
      |bridge f r p-tip f ((r:ℝ)-b) ((r:ℝ)-P) (mix f r) p.1|≤ε) :
    |matrix (bridge f r) ρ θ-fixed f r ρ b P|≤ε := by
  have hi:=bridge_bd d.meas r
  have h₁:=mat_lower hr ht hi (tip_bd d.alt ((r:ℝ)-b) ((r:ℝ)-P) (mix f r-ε)) (by
    filter_upwards [he] with p hp hx hy
    have hw:=(abs_le.mp (hp hx hy)).1
    unfold tip at *
    linarith only [hw])
  have h₂:=mat_upper hr ht hi (tip_bd d.alt ((r:ℝ)-b) ((r:ℝ)-P) (mix f r+ε)) (by
    filter_upwards [he] with p hp hx hy
    have hw:=(abs_le.mp (hp hx hy)).2
    unfold tip at *
    linarith only [hw])
  rw [tip_eq hr d.alt] at h₁ h₂
  unfold fixed
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

lemma mat_high (d:State f r) (ht:Law H θ)
    (he:∀ᵐ p:Pair,p.1∈H→p.2∈H→ A≤ self f r p) :
    A≤ matrix (self f r) θ θ := by
  have h₁:=mat_lower ht ht (self_bd d.meas r) (Bounded.const A) he
  rwa [Hessian.avg_const,ht.total,one_mul] at h₁

lemma perturb {x y v:ℝ} (h:|x-y|≤v) (u:ℝ) : u*y-|u| *v≤u*x := by
  have hh:=(neg_le_abs (u*(x-y))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  linarith only [hh]

#print axioms mat_close
#print axioms mat_high

end Colouring.Continuum.Residual.Arms.Lift
