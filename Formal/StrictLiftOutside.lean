module

public import StrictLiftPartition

@[expose] public section


/-! W11–W18. The low class pays an exact polynomial for every density. -/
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

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

lemma weighted_bit {Z:I→T} (hs:MeasurableSet S)
    (he:∀ᵐ z:I, h (Z z)=true ↔ z∈S) :
    (∫ z in univ,v z*bits h (Z z))=mass v S := by
  rw [Measure.restrict_univ,mass,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases h':z∈S
  · rw [indicator_of_mem h',show bits h (Z z)=1 from Hessian.W_true (hz.mpr h'),mul_one]
  rw [indicator_of_notMem h',show bits h (Z z)=0 from Hessian.W_false (mt hz.mp h'),mul_zero]

variable (hv:Bounded v)
include a b c hv
theorem head_cost :
    ∀ᵐ p:Pair,p.1∈low g →
      (p.2∈head g → charge v h p=mass v (core g)*mass v (head g)) ∧
      (p.2∈high g → charge v h p=mass v univ^2) := by
  have he := Pins.outer a b c
  filter_upwards [ae_before he,ae_after he] with p hi ho hx
  have hu : p.1<lowerCut g := hx.trans_le a.term.sel.orient
  constructor
  · intro hy
    have hn : before v univ (bits h) p=mass v (core g) := by
      refine weighted_bit (Z:=fun z=>(z,p)) measurableSet_Ioi ?_
      filter_upwards [hi,volume.ae_ne (small g)] with z hz hn
      rcases hn.lt_or_gt with h|h
      · exact iff_of_false (fun h' => hy.not_gt ((hz.low h hu).mp h')) h.not_gt
      exact iff_of_true (hz.fill h hx) h
    have hd : after v univ (bits h) p=mass v (high g) :=
      weighted_bit (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioi
        (ho.mono fun _ hz=>hz.low hx hy)
    rw [charge,hn,hd,show mass v univ=mass v (head g)+mass v (high g) from
      mass_rank hv (lowerCut g),add_sub_cancel_right]
  intro hy
  have hn : before v univ (bits h) p=mass v univ :=
    weighted_bit (Z:=fun z=>(z,p)) MeasurableSet.univ
      (hi.mono fun _ hz=>iff_of_true (hz.high hu hy) trivial)
  have hd : after v univ (bits h) p=0 := by
    apply integral_eq_zero_of_ae
    rw [Measure.restrict_univ]
    filter_upwards [ho] with z hz
    exact mul_eq_zero_of_right _ (W_false (hz.stop hu hy))
  rw [charge,hn,hd,sub_zero,sq]

omit hv in
theorem below_cost (v:I→ℝ) :
    ∀ᵐ p:Pair,p.1∈core g → p.2∈low g → charge v h p=0 := by
  filter_upwards [ae_before (Pins.outer a b c)] with p hi hx hy
  unfold charge
  apply mul_eq_zero_of_left
  apply integral_eq_zero_of_ae
  rw [Measure.restrict_univ]
  filter_upwards [hi] with z hz
  exact mul_eq_zero_of_right _ (W_false (hz.last hx hy))

#print axioms head_cost
#print axioms below_cost


end Colouring.Continuum.Residual.Arms.Lift
