module

public import StrictLiftCore

@[expose] public section


/-! W11–W18. The gate contributes one product of four raw masses. -/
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

variable (hv:Bounded v)
include hv
lemma gate_integral (hs:Selected g) :
    box v (core g) (core g) (gateBit g)=mass v (Strip.band g)*mass v (high g) := by
  let S:=Strip.band g ×ˢ high g
  have hm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioi
  have he : S ⊆ core g ×ˢ core g := fun _ h=>⟨h.1.1,hs.orient.trans_lt h.2⟩
  have hw (p:Pair) : power₂ v p*gateBit g p=S.indicator (power₂ v) p := by
    by_cases h:p∈S
    · rw [gateBit,indicator_of_mem h,Pi.one_apply,mul_one,indicator_of_mem h]
    rw [gateBit,indicator_of_notMem h,mul_zero,indicator_of_notMem h]
  rw [box,funext hw,integral_indicator hm,Measure.restrict_restrict hm,inter_eq_self_of_subset_left he,
    Measure.volume_eq_prod,←Measure.prod_restrict]
  exact integral_prod_mul v v

include a b c
theorem core_integral :
    box v (core g) (core g) (charge v h)=
      mass v (core g)^3*mass v (low g)+mass v (low g)*mass v univ*mass v (Strip.band g)*mass v (high g)+
        value v (core g) (missing h) (mass v (core g)-mass v (low g)) := by
  have hf : Bounded (missing h) := paid_bd c.blocks.meas
  have hi:=before_bd hv (show MeasurableSet (core g) from measurableSet_Ioi) hf
  have ho:=after_bd hv (show MeasurableSet (core g) from measurableSet_Ioi) hf
  have hh:=((Bounded.const (X:=Pair) (mass v (core g)*mass v (low g))).add
    ((Bounded.const (mass v (core g))).mul ho))
  have hl:=hh.sub ((Bounded.const (mass v (low g))).mul hi)
  have he:=box_congr v measurableSet_Ioi measurableSet_Ioi (core_cost a b c hv)
  rw [he,box_add hv (hl.sub (hi.mul ho)) ((Bounded.const _).mul (gate_bd _)),
    box_sub hv hl (hi.mul ho),box_sub hv hh ((Bounded.const _).mul hi),
    box_add hv (Bounded.const _) ((Bounded.const _).mul ho),
    box_const,box_scale,box_scale,box_scale,
    gate_integral hv a.term.sel,box_before hv hf,box_after hv hf _ _ measurableSet_Ioi]
  unfold value triple joint
  ring

#print axioms core_integral


end Colouring.Continuum.Residual.Arms.Lift
