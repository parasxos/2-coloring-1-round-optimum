module

public import StrictLiftPrefix

@[expose] public section


/-! W11–W18. The two shared ranks are residual. Full sections survive arbitrary changes of density. -/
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
lemma fixed_slot {Z:I→T} (hs:MeasurableSet S) {k:ℝ}
    (he:∀ᵐ z,z∈S→missing h (Z z)=k) :
    (∫ z in S,v z*missing h (Z z))=mass v S*k := by
  rw [mass,←integral_mul_const]
  refine setIntegral_congr_ae hs ?_
  filter_upwards [he] with z hz h'
  exact congrArg (v z*·) (hz h')

include a c hv
lemma split_first (u:Pair) :
    before v (breadth g l) (missing h) u=before v (J g l) (missing h) u+
      before v (Strip.band g) (missing h) u := by
  exact (split_interval (hv.mul ((paid_bd c.blocks.meas).comp
    (measurable_id.prodMk measurable_const))).int a.term.sel.orient
      (child_gap a c.blocks).1.le).trans (add_comm _ _)

lemma split_last (u:Pair) :
    after v (breadth g l) (missing h) u=after v (J g l) (missing h) u+
      after v (Strip.band g) (missing h) u := by
  exact (split_interval (hv.mul ((paid_bd c.blocks.meas).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).int
      a.term.sel.orient (child_gap a c.blocks).1.le).trans (add_comm _ _)

include b d
theorem inner :
    ∀ᵐ p:Pair,p.1∈J g l → p.2∈J g l →
      let n:=before v (J g l) (missing h) p
      let e:=after v (J g l) (missing h) p
      let N:=before v (breadth g l) (missing h) p
      let D:=after v (breadth g l) (missing h) p
      let z:=mass v (Strip.band g)
      N=n+z ∧ N*D=n*e+z*n+z*e+z^2-((mass v (J g l)+z)*z)*incomingTrace g l p := by
  filter_upwards [ae_after (A a b c d),ae_before (Pins.outer a b c),ae_before c.blocks.residual]
    with p hu hp hr hx hy
  dsimp only
  have hn : before v (Strip.band g) (missing h) p=mass v (Strip.band g)*1 := by
    apply fixed_slot (Z:=fun z=>(z,p)) measurableSet_Ioo
    filter_upwards [hp] with z hz h
    exact sub_eq_self.mpr (W_false (hz.stop h.2 hx.1))
  rw [split_first a c hv,split_last a c hv,hn,mul_one]
  refine ⟨rfl,?_⟩
  by_cases hh:inDeg g p≤l
  · have he : after v (Strip.band g) (missing h) p=mass v (Strip.band g)*0 := by
      apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
      filter_upwards [hu] with z hz h
      exact sub_eq_zero.mpr (W_true ((hz hx hy h).mpr hh)).symm
    have hi : before v (J g l) (missing h) p=mass v (J g l)*1 := by
      apply fixed_slot (Z:=fun z=>(z,p)) measurableSet_Ioo
      filter_upwards [hr] with z hz h'
      have h₀ : h (z,p)≠true := fun e => cut_high (flipOuter_alt a.flat.alt)
        (x:=p.2) (y:=p.1) hh h'.2 ((hz h'.2 hx.2 hy.2).symm.trans e)
      exact sub_eq_self.mpr (W_false h₀)
    rw [he,hi,incomingTrace,indicator_of_mem (show p∈{u|inDeg g u≤l} from hh),Pi.one_apply]
    ring
  have he : after v (Strip.band g) (missing h) p=mass v (Strip.band g)*1 := by
    apply fixed_slot (Z:=fun z=>(p.1,p.2,z)) measurableSet_Ioo
    filter_upwards [hu] with z hz h
    exact sub_eq_self.mpr (W_false (mt (hz hx hy h).mp hh))
  rw [he,incomingTrace,indicator_of_notMem (show p∉{u|inDeg g u≤l} from hh)]
  ring

#print axioms inner


end Colouring.Continuum.Residual.Arms.Lift
