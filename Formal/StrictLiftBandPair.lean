module

public import StrictLiftSides

@[expose] public section


/-! W11–W18. A pair starting in the band either pays a constant or nothing. -/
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

variable (hv:Bounded v) (d:Regime g h l)
include a b c
theorem external (v:I→ℝ) :
    ∀ᵐ p:Pair,p.1∈Strip.band g → p.2∈J g l → before v (breadth g l) (missing h) p=0 := by
  filter_upwards [ae_before (Pins.outer a b c)] with p hi hx hy
  unfold before
  rw [fixed_slot (Z:=fun z=>(z,p)) (v:=v) (h:=h) (k:=0) (S:=breadth g l)
    measurableSet_Ioo (hi.mono fun _ hz _ => sub_eq_zero.mpr (W_true (hz.high hx.2 hy.1)).symm),mul_zero]

include hv d
theorem band_pair :
    ∀ᵐ p:Pair,p.1∈Strip.band g → p.2∈Strip.band g →
      let N:=before v (breadth g l) (missing h) p
      let D:=after v (breadth g l) (missing h) p
      let z:=mass v (Strip.band g)
      N=mass v (J g l)+z-mass v (leftSet g l) ∧ D=z := by
  have hs:=cube_zero_of a b c d.phase.toBorder
  filter_upwards [ae_before hs,ae_after hs,ae_after (Pins.outer a b c),ae_before (B a b c d)]
    with p hi ho hp hb hx hy
  have h₁ : before v (Strip.band g) (missing h) p=mass v (Strip.band g)*1 := by
    apply fixed_slot (Z:=fun z=>(z,p)) measurableSet_Ioo
    filter_upwards [hi] with z hz h'
    exact sub_eq_self.mpr (W_false (hz h' hx hy))
  have h₂ : after v (J g l) (missing h) p=mass v (J g l)*0 := by
    apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
    filter_upwards [hp] with z hz h'
    exact sub_eq_zero.mpr (W_true (hz.high hy.2 h'.1)).symm
  have h₃ : after v (Strip.band g) (missing h) p=mass v (Strip.band g)*1 := by
    apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
    filter_upwards [ho] with z hz h'
    exact sub_eq_self.mpr (W_false (hz hx hy h'))
  have hn : before v (J g l) (missing h) p=mass v (J g l)-mass v (leftSet g l) := by
    have hu : Bounded (Swap.bandBit g l) := Bounded.one.indicator (H_meas ..)
    rw [←band_weight,mass,before,←integral_sub hv.int.integrableOn (hv.mul hu).int.integrableOn]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hb] with z hz h'
    rw [missing,bit_weight (S:=leftSet g l) (x:=z) (hz h' hx hy),Swap.bandBit]; ring
  dsimp only
  rw [split_first a c hv,split_last a c hv,hn,h₁,h₂,h₃]
  constructor <;> ring

#print axioms external
#print axioms band_pair

end Colouring.Continuum.Residual.Arms.Lift
