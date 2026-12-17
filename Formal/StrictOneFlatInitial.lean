module

public import StrictOneFlatScore
public import TreeSplitEqual
public import LowInitial

@[expose] public section


/-! A11. The full initial interval is a single type, including the inverse identity above the larger cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


include a b

theorem initial : Initial g (lowerCut (flipOuter g)) := (flat a b).initial a.term.sel.orient

omit b in
lemma low_zero (hx : x<lowerCut g) : lowerTrace g x = 0 := by
  obtain ⟨y,hy,hy'⟩ := exists_between a.firstLow_term.pos
  exact le_antisymm ((iInf_le_of_le y (iInf_le_of_le hy le_rfl) :
    lowerTrace g x ≤ threshold g (y,x)).trans_eq (a.firstLow_term.low_zero hy' hx))
    (lowerTrace _ _).2.1

omit b in
theorem inverse_high : ∀ᵐ y:I, (lowerTrace g y:ℝ) = inverseTrace g y := by
  let c := a.flat
  filter_upwards [ae_rev (trace_zero_degree c.meas c.alt c.opt),
    ae_rev (full_implies_zero c.meas c.opt),ae_rev (Terminal.graph_null (upperTrace_mono c.alt).measurable),
    volume.ae_ne (1:I)] with y hy hf hn hy'
  rw [← inBand_one c.alt]
  apply measureReal_congr
  filter_upwards [hy,hf,hn,volume.ae_ne (lowerCut g)] with x hx hx' hne hxq
  refine ⟨fun h => le_of_outDeg_zero c.alt (hx'.1 h),fun h => ?_⟩
  have hh : upperTrace g x < y := lt_of_le_of_ne h hne.symm
  have he : x<lowerCut g := by
    rcases lt_or_gt_of_ne hxq with e|e
    · exact e
    rw [upper_after_cut c.alt (by rw [a.upper,a.pin,← a.q_eq];exact e)] at hh
    exact (hh.not_ge y.2.2).elim
  have hp := (hx.1 (after_zero_above c.alt hh 0)).1
  change (inDeg g (x,y):ℝ) = _
  rw [hp,low_zero a he]
  exact sub_zero _

omit b in
lemma low_incidence :
    ∀ᵐ p:Pair, p.1<lowerCut g → (p.1 < lowerTrace g p.2 ↔ upperTrace g p.1 < p.2) := by
  have mp : MeasurePreserving (Prod.swap:Pair → Pair) volume volume := Measure.measurePreserving_swap
  let c := a.flat
  filter_upwards [trace_zero_degree c.meas c.alt c.opt,full_implies_zero c.meas c.opt,
    Terminal.graph_null (upperTrace_mono c.alt).measurable,
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (lowerTrace_mono c.alt).measurable)]
    with p hd hf hn he hx
  refine ⟨fun h => lt_of_le_of_ne (le_of_outDeg_zero c.alt
    (hf.1 (inDeg_one_of_lt c.alt h))) hn.symm,fun h => ?_⟩
  have hp := (hd.1 (after_zero_above c.alt h 0)).1
  rw [low_zero a hx] at hp
  exact lt_of_le_of_ne (le_lowerTrace_of_inDeg_one c.alt (show (inDeg g p:ℝ)=1 from hp.trans
    (sub_zero _))) he

theorem left_pin : ∀ᵐ v:T, v.1<lowerCut (flipOuter g) →
    (g v=true ↔ upperTrace g v.2.1 < v.2.2) := by
  filter_upwards [(initial a b).bitL,measurePreserving_snd.quasiMeasurePreserving.ae (low_incidence a),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae
      (volume.ae_ne (lowerCut g))),measurePreserving_snd.quasiMeasurePreserving.ae
        (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I)))]
    with v he hh hn hz hi
  rw [he hi]
  rcases lt_or_gt_of_ne hn with h|h
  · exact hh h
  have hu : upperCut g < (v.2.1:ℝ) := by rw [a.upper,a.pin,← a.q_eq];exact h
  rw [upper_after_cut a.flat.alt hu]
  exact iff_of_false (fun he => h.not_ge (he.le.trans (lower_le_cut (lt_of_le_of_ne v.2.2.2.2 hz))))
    (not_lt.mpr v.2.2.2.2)

theorem effective_width : bCut f < q f-t f-area f/u f := by
  rw [lt_sub_comm,div_lt_iff₀ (upos a.active.sel)]
  linarith only [a.strict_b,zero b]

#print axioms initial
#print axioms left_pin
#print axioms inverse_high
#print axioms effective_width

end Colouring.Continuum.OneFlat
