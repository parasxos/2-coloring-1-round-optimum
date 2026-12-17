module

public import StrictLiftOutside

@[expose] public section


/-! W11–W18. Complement the retained event and charge the external gate exactly. -/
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

def gateBit (g:Rule) := ((Strip.band g) ×ˢ (high g)).indicator (1:Pair→ℝ)
lemma gate_bd (g:Rule) : Bounded (gateBit g) :=
  Bounded.one.indicator (measurableSet_Ioo.prod measurableSet_Ioi)

variable (hv:Bounded v)
include hv
lemma split_bit {Z:I→T} (hh:Measurable h) (hm:Measurable Z) {u:ℝ}
    (he:∀ᵐ z,z∈low g→bits h (Z z)=u) :
    (∫ z in univ,v z*bits h (Z z))=mass v (core g)-(∫ z in core g,v z*missing h (Z z))+mass v (low g)*u := by
  have hi := (hv.mul ((Collapse.bbits hh).comp hm)).int
  have hn : (∫ z in low g,v z*bits h (Z z))=mass v (low g)*u := by
    rw [mass,←integral_mul_const]
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [he] with z hz h'
    exact congrArg (v z*·) (hz h')
  have hj : (∫ z in core g,v z*missing h (Z z))=mass v (core g)-(∫ z in core g,v z*bits h (Z z)) := by
    simp only [missing,mul_sub,mul_one]
    rw [mass,integral_sub hv.int.integrableOn hi.integrableOn]
  rw [Measure.restrict_univ,WeightedLayer.split_cut hi (small g),hn,hj]
  ring

include a b c
theorem core_cost : ∀ᵐ p:Pair,p.1∈core g → p.2∈core g →
    charge v h p=
      mass v (core g)*mass v (low g)+mass v (core g)*after v (core g) (missing h) p -
      mass v (low g)*before v (core g) (missing h) p -
      before v (core g) (missing h) p*after v (core g) (missing h) p +
      (mass v (low g)*mass v univ)*gateBit g p := by
  have he := Pins.outer a b c
  filter_upwards [ae_before he,ae_after he,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with u hi ho hx hy hu hv'
  have hn : before v univ (bits h) u=mass v (core g)-before v (core g) (missing h) u+
      mass v (low g)*gateBit g u := by
    refine split_bit hv c.blocks.meas (show Measurable fun z:I=>(z,u) by fun_prop) ?_
    filter_upwards [hi] with z hz h'
    rcases hx.lt_or_gt with h|h
    · have h₀ : u.1∈Strip.band g := ⟨hu,h⟩
      rcases hy.lt_or_gt with he|he
      · rw [gateBit,indicator_of_notMem (show u∉Strip.band g ×ˢ high g from fun h => he.not_gt h.2)]
        exact W_false fun e=>he.not_gt ((hz.low h' h).mp e)
      rw [gateBit,indicator_of_mem (show u∈Strip.band g ×ˢ high g from ⟨h₀,he⟩)]
      exact W_true ((hz.low h' h).mpr he)
    rw [gateBit,indicator_of_notMem (show u∉Strip.band g ×ˢ high g from fun e=>h.not_gt e.1.2)]
    exact W_false (hz.stop (h'.trans_le a.term.sel.orient) h)
  have hd : after v univ (bits h) u=mass v (core g)-after v (core g) (missing h) u+
      mass v (low g)*0 := by
    refine split_bit hv c.blocks.meas (show Measurable fun z:I=>(u.1,u.2,z) by fun_prop) ?_
    filter_upwards [ho] with z hz h'
    exact W_false (hz.last hv' h')
  rw [charge,hn,hd,show mass v univ=mass v (low g)+mass v (core g) from mass_rank hv (small g)]
  by_cases hh:u∈Strip.band g ×ˢ high g
  · have he : after v (core g) (missing h) u=mass v (core g) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards [ho] with z hz _
      change v z*(1-W h u.1 u.2 z)=v z
      rw [W_false (hz.stop hh.1.2 hh.2),sub_zero,mul_one]
    rw [he];ring
  rw [gateBit,indicator_of_notMem hh]
  ring

#print axioms core_cost


end Colouring.Continuum.Residual.Arms.Lift
