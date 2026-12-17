module

public import TreeSegmentCombo
public import StrictLiftGift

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


open WeightedLayer (rise rise_pos)
def Mixed (f:Rule) (r:I) (P:ℝ) (p:Pair) :=
    p.1<lowerCut f → p.1<lowerCut (flipOuter f) → plateauRank (flipOuter f)<p.2 →
    bridge f r p≤base_mixed f r-((r:ℝ)-plateauLength (flipOuter f))*WeightedLayer.rise (flipOuter f) p.1-
        ((r:ℝ)-P)*WeightedLayer.rise f p.1 ∧
    (WeightedLayer.rise f p.1=0 → WeightedLayer.rise (flipOuter f) p.1=0 → bridge f r p=base_mixed f r) ∧
    (plateauRank f=lowerCut f → bridge f r p=base_mixed f r-
        ((r:ℝ)-plateauLength (flipOuter f))*WeightedLayer.rise (flipOuter f) p.1-
        ((r:ℝ)+plateauLength (flipOuter f))*WeightedLayer.rise f p.1)

lemma mixed_meas (hf:Measurable f) (ha:Alternating f) (r:I) (P:ℝ) :
    MeasurableSet {p|Mixed f r P p} := by
  have hm : Measurable (bridge f r) :=
    ((Lift.kernel_bd hf r).meas.add ((Lift.kernel_bd hf r).meas.comp measurable_swap)).add
      (measurable_const.mul ((m₁_bd hf).meas.comp measurable_fst))
  have hl : Measurable (fun p:Pair=>WeightedLayer.rise f p.1) := (rise_bd ha).meas.comp measurable_fst
  have hr : Measurable (fun p:Pair=>WeightedLayer.rise (flipOuter f) p.1) := (rise_bd (flipOuter_alt ha)).meas.comp measurable_fst
  exact (measurableSet_lt measurable_fst measurable_const).imp
    ((measurableSet_lt measurable_fst measurable_const).imp
      ((measurableSet_lt measurable_const measurable_snd).imp
        ((measurableSet_le hm ((measurable_const.sub (measurable_const.mul hr)).sub
          (measurable_const.mul hl))).inter
          (((measurableSet_eq_fun hl measurable_const).imp
            ((measurableSet_eq_fun hr measurable_const).imp (measurableSet_eq_fun hm measurable_const))).inter
           ((measurableSet_eq_fun measurable_const measurable_const).imp
             (measurableSet_eq_fun hm ((measurable_const.sub (measurable_const.mul hr)).sub
               (measurable_const.mul hl))))))))

theorem terminal_mixed (d:Swap.Ready f r) {P:ℝ}
    (hc:∀ᵐ z,lowerCut f<z → tailWidth f z≤P) :
    let k:=1-(r:ℝ)
    let v:=1-q f
    let b:=plateauLength (flipOuter f)
    let p':=1-t f
    let U:=q f*v-WeightedLayer.total f
    let W:=t f*p'-WeightedLayer.total (flipOuter f)
    let base:=4*k+U+W+(r:ℝ)*(v+p')
    ∀ᵐ p:Pair,p.1<lowerCut f → p.1<lowerCut (flipOuter f) → plateauRank (flipOuter f)<p.2 →
      bridge f r p≤base-((r:ℝ)-b)*WeightedLayer.rise (flipOuter f) p.1-((r:ℝ)-P)*WeightedLayer.rise f p.1 ∧
      (WeightedLayer.rise f p.1=0 → WeightedLayer.rise (flipOuter f) p.1=0 → bridge f r p=base) ∧
      (plateauRank f=lowerCut f → bridge f r p=base-
        ((r:ℝ)-b)*WeightedLayer.rise (flipOuter f) p.1-((r:ℝ)+b)*WeightedLayer.rise f p.1) := by
  let hf:=d.fit.meas
  let ha:=d.fit.alt
  have hs : ∀ᵐ p:Pair,Mixed f r P p.swap := by
    have hm : MeasurableSet {p:Pair|Mixed f r P p.swap} :=
      (mixed_meas hf ha r P).preimage measurable_swap
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [d.regular] with y hy
    by_cases h : plateauRank (flipOuter f)<y
    case neg => exact Eventually.of_forall fun x _ _ hy => (h hy).elim
    obtain ⟨hl,hr⟩:=hy h
    filter_upwards [mixed_combo d hl hr,volume.ae_ne (0:I)] with x he hn hx ht _
    have hx' : 0<x := lt_of_le_of_ne x.2.1 (Ne.symm hn)
    have hm:=mixed_missing hl hf ha d.fit.response hx' hc
    have hb : 0≤plateauLength (flipOuter f) := sub_nonneg.mpr (plateauRank (flipOuter f)).2.2
    have hu := mul_nonneg hb (le_max_right ((upperTrace f x:ℝ)-plateauCut f) 0)
    change ((∫ z,D f x z)-Hessian.outer f x y) ∈ Icc (baseline f) (baseline f+P*WeightedLayer.rise f x) at hm
    simp only [Prod.swap_prod_mk,he hx ht]
    refine ⟨by linarith only [hm.2,hu],?_,?_⟩
    · intro h₁ h₂
      have hh : (upperTrace f x:ℝ)≤plateauCut f :=
        (show (upperTrace f x:ℝ)≤q f from (sub_nonpos.mp h₁.le)).trans d.fit.left
      rw [max_eq_right (sub_nonpos.mpr hh),h₁,h₂]
      rw [h₁] at hm
      linarith only [hm.1,hm.2]
    · intro hz
      have hcap : ∀ᵐ z,lowerCut f<z → 1-(upperTrace f z:ℝ)≤0 := by
        refine Eventually.of_forall fun z he => ?_
        rw [upper_after_cut ha (by rw [d.closed];exact (hz.trans_lt he))]
        simp
      have hm' := mixed_missing hl hf ha d.fit.response hx' hcap
      have hh : (upperTrace f x:ℝ)-plateauCut f=WeightedLayer.rise f x := by
        change (upperTrace f x:ℝ)-(plateauRank f:ℝ)=_
        rw [hz];rfl
      rw [hh,max_eq_left (rise_pos f hx')]
      linarith only [hm'.1,hm'.2]
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs

#print axioms terminal_mixed

end Colouring.Continuum.Residual.Arms.Lift

