module

public import StrictLiftInner

@[expose] public section


/-! W11–W18. Exact cost of an incident pair joining the residual to the band. -/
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

def markA (g:Rule) (l:I) (p:T):ℝ := incomingTrace g l (p.1,p.2.1)

lemma bit_weight {α:Type} {S:Set α} {x:α} {v:T}
    (h₀ : h v=true ↔ x∈S) : bits h v=S.indicator (1:α→ℝ) x := by
  by_cases hx : x∈S
  · rw [indicator_of_mem hx,Pi.one_apply]; exact W_true (h₀.mpr hx)
  rw [indicator_of_notMem hx]; exact W_false (mt h₀.mp hx)

lemma band_weight (v:I→ℝ) (g:Rule) (l:I) :
    (∫ x in J g l,v x*Swap.bandBit g l x)=mass v (leftSet g l) := by
  have he : (fun x=>v x*Swap.bandBit g l x)=(leftSet g l).indicator v := by
    funext x
    by_cases h:x∈leftSet g l <;> simp [Swap.bandBit,indicator,h]
  rw [he]
  rw [integral_indicator (H_meas ..),Measure.restrict_restrict (H_meas ..),
    inter_eq_left.mpr (H_J ..)]
  rfl

variable (hv:Bounded v) (d:Regime g h l)
include a b c hv d
theorem border :
    ∀ᵐ p:Pair,p.1∈J g l → p.2∈Strip.band g →
      let n:=before v (J g l) (markA g l) p
      let N:=before v (breadth g l) (missing h) p
      let D:=after v (breadth g l) (missing h) p
      let z:=mass v (Strip.band g)
      let w:=mass v (J g l)+z
      N=w-n ∧ N*D=w*z-w*z*Swap.bandBit g l p.1-z*n := by
  filter_upwards [ae_before (Pins.outer a b c),ae_after (Pins.outer a b c),ae_before (A a b c d),
    ae_after (B a b c d),ae_before (A_zero_of a b c d.phase.toBorder)]
    with p hi ho ha hb hc hx hy
  dsimp only
  have hn : before v (J g l) (missing h) p=
      mass v (J g l)-before v (J g l) (markA g l) p := by
    have hu := (incoming_bd a.flat.meas l).comp
      (measurable_id.prodMk (measurable_const (a:=p.1)))
    erw [mass,before,before,←integral_sub hv.int.integrableOn (hv.mul hu).int.integrableOn]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ha] with z hz h'
    simp only [missing,id_eq,incomingTrace,bit_weight (S:={u:Pair|inDeg g u≤l}) (x:=(z,p.1)) (hz h' hx hy)]
    ring
  have h₁ : before v (Strip.band g) (missing h) p=mass v (Strip.band g)*1 := by
    apply fixed_slot (Z:=fun z=>(z,p)) measurableSet_Ioo
    filter_upwards [hi] with z hz h'
    exact sub_eq_self.mpr (W_false (hz.stop h'.2 hx.1))
  have h₂ : after v (J g l) (missing h) p=mass v (J g l)*0 := by
    apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
    filter_upwards [ho] with z hz h'
    exact sub_eq_zero.mpr (W_true (hz.high hy.2 h'.1)).symm
  have h₃ : after v (Strip.band g) (missing h) p=mass v (Strip.band g)*(1-Swap.bandBit g l p.1) := by
    apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
    filter_upwards [hb] with z hz h'
    exact congrArg (1-·) (bit_weight (hz hx hy h'))
  rw [split_first a c hv,split_last a c hv,hn,h₁,h₂,h₃]
  refine ⟨by ring,?_⟩
  by_cases hh:p.1∈leftSet g l
  · have he : before v (J g l) (markA g l) p=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ha,hc] with z hz hw h'
      have hi : (z,p.1)∉{u:Pair | inDeg g u≤l} :=
        mt (hz h' hx hy).mpr (hw h' hh hy)
      rw [markA,incomingTrace,indicator_of_notMem hi,mul_zero]; rfl
    rw [he]; ring
  rw [Swap.bandBit,indicator_of_notMem hh]
  ring

#print axioms border

end Colouring.Continuum.Residual.Arms.Lift
