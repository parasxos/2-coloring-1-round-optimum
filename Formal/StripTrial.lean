module

public import SpikeReduction
public import StripBorder
public import StrictShellFinal
public import StrictResetFinal
public import SharpStripFinal
public import TreeSplitLast

@[expose] public section


/-! A07 to A09. A single competing type gives the strict shell test.
No optimality is assumed of a residual restriction. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

variable (c : Endpoint f g e X s m) (b : Prefix f g h l p)
include c b

theorem shell_of_strict (hl : (l:ℝ) < spikeTarget f)
    (hs : u f*bCut f < u f*(q f-t f)+area (flipOuter f)-area f) :
    ∃ w₀ w₁, Shell f g l w₀ w₁ := by
  obtain ⟨r,hr,hLast⟩ := b.blocks.last
  have hd := unitInterval.symm_le_symm.mpr b.flat
  have hb : 0 < bCut f := c.active.bpos
  have he : (r:ℝ)-(σ l:ℝ)=bCut f := by rw [hr,unitInterval.coe_symm_eq];ring
  have hw : σ l ≤ r := show (σ l:ℝ) ≤ (r:ℝ) from (sub_nonneg.mp (he.symm ▸ hb.le : 0 ≤ (r:ℝ)-(σ l:ℝ)))
  have hp : 0 < bCut f*(u f*(q f-t f-bCut f)+area (flipOuter f)-area f) :=
    mul_pos hb (by linarith only [hs])
  have best := Split.best b.meas b.opt
  refine of_marker c b hl hp ?_
  filter_upwards [border c b (b.last_block c hr hLast) hLast,ready c b,
    best.clone_constant (event_meas b.meas)] with i hi hd' hc h₁ h₂
  let a := mark h b.meas i
  let d := a.single g l
  let j := d.join g (σ l) r
  have hgain := d.join_gain c b.meas hd hw (hi h₁ h₂)
  rw [he] at hgain
  have hcost := a.cost_bound c b (hd' h₁ h₂)
  have hmax : j.value h ≤ a.value h := by
    have ho := Stripe.score_orig b.meas i
    rw [hc, mul_one] at ho
    exact (Stripe.score_top b.meas best j.bl j.bc j.br).trans_eq ho.symm
  exact le_trans hgain.symm.le ((sub_le_sub hmax le_rfl).trans hcost)

omit b in
theorem step (hB : 0 < area (flipOuter f))
    (hs : u f*bCut f < u f*(q f-t f)+area (flipOuter f)-area f) : Extension f g := by
  obtain ⟨k,hk,_⟩ := binary_root
  intro h l p b hl
  obtain ⟨w₀,w₁,d⟩ := shell_of_strict c b hl hs
  exact layer_or_triangle c b hB hl (d.conclusion c b hk hB (c.spike_gap_lower hB) (hl.trans_le (min_le_right _ _)))

#print axioms shell_of_strict
#print axioms step
end Colouring.Continuum.Strip
