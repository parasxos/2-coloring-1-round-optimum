module

public import TreeGiftTrial

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)


variable {f:Rule} {r x y : I}


open PairStep

theorem diagonal_plain (s:State f r) (o:Stable f r) :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<lowerCut f →
      (1-(r:ℝ))^2 -
      (t f-r+WeightedLayer.rise (flipOuter f) p.1)*(q f-r+WeightedLayer.rise f p.2) ≤
      WeightedLayer.pairValue f r p := by
  let U:=fun p:Pair=>if p.2<lowerCut f then Ioi (upperTrace (flipOuter f) p.1) else univ
  let V:=fun p:Pair=>if p.1<lowerCut (flipOuter f) then Ioi (upperTrace f p.2) else univ
  have ha:=s.alt
  have hf:=s.meas
  have h:=Measure.measurePreserving_swap.quasiMeasurePreserving.ae s.flip.nondegenerate
  have h':=Measure.measurePreserving_swap.quasiMeasurePreserving.ae s.flip.active
  have gu : Guard f (PairStep.trial inward U) := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae s.active,at_first h] with z hz ht he
    apply ite_eq_left
    change z.1∈U z.2
    unfold U
    split
    next hx => exact he.elim (fun h => (hx.not_ge (hz h).2.le).elim) (fun h => (ht.mp h).2)
    exact mem_univ _
  have gv : Guard f (PairStep.trial outward V) := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae s.nondegenerate,at_first h'] with z hz ht he
    apply ite_eq_left
    change z.2.2∈V (z.1,z.2.1)
    unfold V
    split
    next hx => exact he.elim (fun h => (hz.mp h).2) (fun h => (hx.not_ge (ht h).2.le).elim)
    exact mem_univ _
  have ic {P:Prop} [Decidable P] {x:I} {S:Set I} :
      (x∈if P then S else univ) ↔ (P → x∈S) := by by_cases h:P <;> simp [h]
  have hu : MeasurableSet {z : Pair × I | z.2 ∈ U z.1} := by
    simp only [U,ic,mem_Ioi]
    exact (measurableSet_lt measurable_fst.snd measurable_const).imp
      (measurableSet_lt ((upperTrace_mono (flipOuter_alt ha)).measurable.comp measurable_fst.fst)
        measurable_snd)
  have hv : MeasurableSet {z : Pair × I | z.2 ∈ V z.1} := by
    simp only [V,ic,mem_Ioi]
    exact (measurableSet_lt measurable_fst.fst measurable_const).imp
      (measurableSet_lt ((upperTrace_mono ha).measurable.comp measurable_fst.snd)
        measurable_snd)
  have he:=ordered_response_of_gain hf _ _ hu hv (guard_gain hf o
    (PairStep.trial_meas inward hu) (PairStep.trial_meas outward hv) gu gv)
  filter_upwards [he,measurePreserving_fst.quasiMeasurePreserving.ae (zero_cost s.flip),
    measurePreserving_snd.quasiMeasurePreserving.ae (zero_cost s)] with p hp hx hy hl hr
  change (1-(r:ℝ))*(volume.real (U p)+volume.real (V p))-
    volume.real (U p)*volume.real (V p)-
    (∫ z in U p,D (flipOuter f) p.1 z)-
    (∫ z in V p,D f p.2 z) ≤ WeightedLayer.pairValue f r p at hp
  unfold U V at hp
  rw [if_pos hr,if_pos hl,mass_upper,mass_upper,hx hl,hy hr] at hp
  unfold WeightedLayer.rise t
  linarith only [hp]

#print axioms diagonal_plain

end Colouring.Continuum.Residual.Arms.Lift

