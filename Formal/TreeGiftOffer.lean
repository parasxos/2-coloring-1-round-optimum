module

public import TreeSegmentMixed
public import SharpJointTrial
public import TreeOrdered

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


/-! W16. Ordered changes inside the child must preserve each active row. -/

variable (d:Swap.Ready f r) (s:State f r)
include d in
lemma short_left (hx:x∈short f r) : x<lowerCut f := by
  have he:(x:ℝ)<(r:ℝ)+plateauLength (flipOuter f):=hx.2
  have hh:plateauLength (flipOuter f)<q f-(r:ℝ):=d.fit.room
  exact show (x:ℝ)<q f by linarith

open PairStep

lemma guard_gain {u v:Rule} (hf:Measurable f) (ho:Stable f r)
    (hu:Measurable u) (hv:Measurable v) (gu:Guard f u) (gv:Guard f v) :
    ∀ᵐ p,PairStep.gain (2-2*(1-(r:ℝ))) f u v p≤0 := by
  let t:=2-2*(1-(r:ℝ))
  apply ae_nonpos (gain_meas t hf hu hv) (gain_int t hf hu hv)
  intro S hs hi
  apply patch_bound_of_comparison t hf hu hv _ hs hi
  let k := PairStep.patch S f u v
  have hk:Measurable k:=patch_meas hs hf hu hv
  have he:Guard f k := by
    filter_upwards [gu,gv,pair_bits hf] with z hu' hv' hf' hz
    unfold k PairStep.patch
    split_ifs
    · exact hu' hz
    · exact hv' hz
    exact hz.elim hf'.1 hf'.2
  have he':=(ho.best k hk he)
  change tilt t (point f) ≤ tilt t (point k)
  change (1-(r:ℝ))*Colouring.Continuum.mean k-Tree.J (event k) ≤
    (1-(r:ℝ))*Colouring.Continuum.mean f-Tree.J (event f) at he'
  simp only [t,tilt,point,agreement_event hf,agreement_event hk]
  linarith only [he']

def extras (f:Rule) (r x:I) := {w : I|w<lowerCut f ∧
  1+(r:ℝ)<(upperTrace (flipOuter f) x:ℝ)+(upperTrace f w:ℝ)}

def giveU (f:Rule) (r:I) (p:Pair) :=
  if p.2∈short f r then Ioi (upperTrace (flipOuter f) p.1) else univ

def giveV (f:Rule) (r:I) (p:Pair) :=
  if p.1∈short f r then Ioi (upperTrace f p.2) ∪ extras f r p.1 else univ

lemma extras_meas (ha:Alternating f) (r x:I) : MeasurableSet (extras f r x) :=
  measurableSet_Iio.inter (measurableSet_lt measurable_const
    (measurable_const.add (upperTrace_mono ha).measurable.subtype_val))

private lemma in_cond {P:Prop} [Decidable P] {x:I} {S:Set I} :
    (x∈if P then S else univ) ↔ (P → x∈S) := by
  by_cases h:P <;> simp [h]

lemma U_meas (ha:Alternating f) (r:I) :
    MeasurableSet {z : Pair × I | z.2 ∈ giveU f r z.1} := by
  simp only [giveU,in_cond,mem_Ioi]
  exact ((short_meas f r).preimage measurable_fst.snd).imp
    (measurableSet_lt ((upperTrace_mono (flipOuter_alt ha)).measurable.comp measurable_fst.fst)
      measurable_snd)

lemma V_meas (ha:Alternating f) (r:I) :
    MeasurableSet {z : Pair × I | z.2 ∈ giveV f r z.1} := by
  simp only [giveV,in_cond,mem_union,mem_Ioi,extras,mem_ofPred_eq]
  exact ((short_meas f r).preimage measurable_fst.fst).imp
    ((measurableSet_lt ((upperTrace_mono ha).measurable.comp measurable_fst.snd)
      measurable_snd).union ((measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const (((upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val.comp
          measurable_fst.fst).add ((upperTrace_mono ha).measurable.subtype_val.comp measurable_snd)))))

include d s in
lemma protected_offer :
    Guard f (PairStep.trial inward (giveU f r)) ∧ Guard f (PairStep.trial outward (giveV f r)) := by
  have h:=Measure.measurePreserving_swap.quasiMeasurePreserving.ae s.flip.nondegenerate
  have h':=Measure.measurePreserving_swap.quasiMeasurePreserving.ae s.flip.active
  constructor
  · filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae s.active,at_first h] with z hz ht he
    apply ite_eq_left
    change z.1∈giveU f r z.2
    unfold giveU
    split
    next hx =>
      exact he.elim (fun h => ((short_left d hx).not_ge (hz h).2.le).elim) (fun h => (ht.mp h).2)
    exact mem_univ _
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae s.nondegenerate,at_first h'] with z hz ht he
  apply ite_eq_left
  change z.2.2∈giveV f r (z.1,z.2.1)
  unfold giveV
  split
  next hx =>
    exact he.elim (fun h => Or.inl (hz.mp h).2) (fun h => (hx.1.not_ge (ht h).2.le).elim)
  exact mem_univ _

#print axioms protected_offer

end Colouring.Continuum.Residual.Arms.Lift

