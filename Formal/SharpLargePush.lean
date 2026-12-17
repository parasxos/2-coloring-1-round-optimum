module

public import SharpLargeExtra

@[expose] public section


/-! A12 §6. Optimality of the trial forces equal neighboring widths,
yielding a strictly longer prefix of the same kind. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)
  (ho : Optimal 0 (trial g h r (σ l)))

include a b c d hr ho
lemma extra_joint {w:I} (hw : σ l < w)
    (hv : ∀ᵐ i, σ l < i → i < w → p.lo i = σ l ∧ p.hi i = w) :
    Split.Joint g (trial g h r (σ l)) w (σ l) r := by
  have he := d.stop hr
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  refine ⟨trial_meas a.flat.alt c.meas _ _,ho,hw,he,d.short_cut a hr,Layer.order a,
    ?_,?_,?_,?_,?_,?_⟩
  · exact (extra_idle a b c d hr).mono fun _ he h' => he (h'.imp_left fun hx hi => hx.not_gt hi.1)
  · filter_upwards [trial_outer a b c d hr,c.lower_pin a] with v he hp hx hi
    rw [he fun h => hx.not_gt h.1.1]
    rw [OneFlat.end_cut a b] at hp
    exact hp hx ((d.high hr).trans hi)
  · filter_upwards [trial_outer a b c d hr,c.low_out a] with v he hp hi hz
    rw [he fun h => hz.not_gt h.2.2.1]
    exact hp ((Layer.less_cut a).trans hi) hz
  · filter_upwards [extra_center a b c d hr,mp.quasiMeasurePreserving.ae hv,
      mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l))] with v h₀ hp hn hx hi hz ht
    rw [h₀ hx hi.1 hz ht]
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp only [Blocks.push,hl.not_gt,hl,ite_false,false_and,false_or,true_and,unitInterval.symm_symm]
    obtain ⟨h₁,h₂⟩ := hp hl hi.2
    simp only [Blocks.push,hl,hl.not_gt,he.trans hl,ite_true,h₁,h₂,false_and,or_false,true_and]
  · filter_upwards [extra_wing a b c d hr,measurePreserving_fst.quasiMeasurePreserving.ae hv]
      with v h₀ hp hx hi hz hz'
    rw [h₀ ((d.short_cut a hr).trans hx.1) hi.1 hz hz' (.inl hx.1)]
    by_cases h' : σ l < v.1
    · simp only [Blocks.push,h',ite_true,(hp h' hx.2).1,hx.1,true_and]
      exact ⟨Or.inl,fun h => h.elim id fun hl => hl.trans he⟩
    simp only [Blocks.push,h',ite_false,hx.1,true_and,false_and,false_or,unitInterval.symm_symm]
  filter_upwards [extra_cross a b c d hr] with v h₀ hx hi hz
  exact h₀ hx hi.1 hi.2 hz

lemma extra_width : (σ r:ℝ)-(l:ℝ)=bCut f := by
  obtain ⟨w,hw,hv⟩ := c.blocks.last
  have he : σ l < w := by
    change 1-(l:ℝ) < (w:ℝ)
    linarith only [hw,show 0 < bCut f from a.active.bpos]
  have hg : σ (firstLow f) < r := by rw [OneFlat.end_cut a b];exact d.high hr
  have hu := (extra_joint a b c d hr ho he hv).lengths a hg.le
  change 1-(l:ℝ)-r = (w:ℝ)-(1-(l:ℝ)) at hu
  rw [unitInterval.coe_symm_eq]
  linarith only [hw,hu]

theorem extra_prefix : Prefix f g (trial g h r (σ l)) (σ r) (p.push l (σ r)) := by
  have hw : l < σ r := by simpa using unitInterval.symm_lt_symm.mpr (d.stop hr)
  have he : σ r ≤ firstLow f := by
    rw [← unitInterval.symm_le_symm,unitInterval.symm_symm,OneFlat.end_cut a b]
    exact (d.high hr).le
  have hi := extra_idle a b c d hr
  refine ⟨⟨trial_meas a.flat.alt c.meas _ _,ho,?_,?_,?_⟩,
    c.blocks.push hw (extra_width a b c d hr ho),c.size.trans hw.le,he,
    ?_,?_,?_,hi⟩
  · filter_upwards [hi] with v hv _ hx _
    exact hv (.inl (fun h => hx.not_gt h.1))
  · filter_upwards [hi] with v hv _ hx _
    exact hv (.inl (fun h => hx.not_gt h.2.1))
  · filter_upwards [hi] with v hv hx _
    exact hv (.inl (fun h => (hx.trans_le a.firstLow_term.leL).not_gt h.1))
  · rw [unitInterval.symm_symm]
    exact extra_center a b c d hr
  · rw [unitInterval.symm_symm]
    exact extra_wing a b c d hr
  rw [unitInterval.symm_symm]
  exact extra_cross a b c d hr

#print axioms extra_prefix
end Colouring.Continuum.Large
