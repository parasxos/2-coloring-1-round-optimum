module

public import SharpReflect
public import TreeVariation

@[expose] public section


/-!
C10. Coupling of two overlapping windows for the reflected rule.
The sole geometric input beyond Onset is the high rectangle of C09.
All changes of variables are with respect to the joint product law.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ} {s : I}

theorem first_spectator_ae (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hs : (s:ℝ) = 1-τ)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0) :
    ∀ᵐ p : T, p.2.1 < lowerCut f → p.1 < s → (f p = true ↔ upperTrace f p.2.1 < p.2.2) := by
  let P := fun p : T => p.2.1 < lowerCut f → p.1 < s → (f p = true ↔ upperTrace f p.2.1 < p.2.2)
  have hm : MeasurableSet {p | P p} :=
    (measurableSet_lt measurable_snd.fst measurable_const).imp
      ((measurableSet_lt measurable_fst measurable_const).imp
        ((measurableSet_eq_fun hf measurable_const).iff
          (measurableSet_lt ((upperTrace_mono ha).measurable.comp measurable_snd.fst)
            measurable_snd.snd)))
  change ∀ᵐ p : T, P p
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [Measure.ae_ne volume (0:I)] with x hx
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae
    (p := fun p : I × I => P (x,p)) (hm.preimage (measurable_const.prodMk measurable_id))]
  filter_upwards [low_spectator ha ht hu hb hr] with i hi
  filter_upwards [hi] with y hy
  intro hi' hx'
  have px : 0 < x := lt_of_le_of_ne (show (0:I) ≤ x from x.2.1) hx.symm
  have dx : (x:ℝ) < 1-τ := (show (x:ℝ) < s from hx').trans_eq hs
  exact ((hy hi').2 x px dx).trans (hy hi').1

structure MarkGood (f : Rule) (s : I) (p : T) : Prop where
  center : 0 < p.2.1
  first : p.2.1 < lowerCut f → p.1 < s → (f p = true ↔ upperTrace f p.2.1 < p.2.2)
  last : p.2.1 < lowerCut (flipOuter f) → p.2.2 < s →
    (f p = true ↔ upperTrace (flipOuter f) p.2.1 < p.1)
  high : lowerCut (flipOuter f) < p.1 → p.2.1 < s → lowerCut f < p.2.2 → f p = true

theorem markGood_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hhigh : ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true) : ∀ᵐ p : T, MarkGood f s p := by
  obtain ⟨_,_,_,_,_,hb,hb'⟩ := a.cuts
  have hr := a.no_ties.and a.response
  have hL := first_spectator_ae a.meas a.alt a.pos a.lt hr hs hb
  have hR := first_spectator_ae (flipOuter_meas a.meas) (flipOuter_alt a.alt)
    a.pos a.lt (flipOuter_strict hr) hs (fun x y hx hy => hb' y x hy hx)
  have mp : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [hL,reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually hR,hhigh,
    mp.quasiMeasurePreserving.tendsto_ae.eventually (Measure.ae_ne volume (0:I))]
    with p hl hr' hh hp
  exact ⟨lt_of_le_of_ne (show 0 ≤ p.2.1 from p.2.1.2.1) (Ne.symm hp),hl,hr',hh⟩

private theorem couple_first {x i j t q : I}
    (ht : s < t) (hq : s < q) (et : t = lowerCut (flipOuter f)) (eq : q = lowerCut f)
    (hx : x ≠ t)
    (h1 : MarkGood f s (reflectLow s x,chooseLow s t x i,j))
    (h2 : MarkGood f s (reflectLow s x,
      if x < t ∨ q < j then reflectLow s i else i,chooseLow s t i j)) :
    f (reflectLow s x,chooseLow s t x i,j) = true ↔
    f (reflectLow s x,if x < t ∨ q < j then reflectLow s i else i,chooseLow s t i j) = true := by
  by_cases hj : j < s
  · have hjq := (hj.trans hq).not_gt
    simp only [hjq,or_false] at h2 ⊢
    by_cases hi : i < t
    · have hcenter : chooseLow s t x i < lowerCut (flipOuter f) := by
        rw [← et,chooseLow]
        split
        · exact (reflectLow_lt ht.le i).mpr hi
        · exact hi
      have hj' : chooseLow s t i j < s := by
        rw [chooseLow,ite_eq_left hi]
        exact (reflectLow_lt le_rfl _).mpr hj
      exact (h1.last hcenter hj).trans (h2.last hcenter hj').symm
    · rw [show chooseLow s t i j = j from ite_eq_right hi]; rfl
  · have hfix : chooseLow s t i j = j := by simp [chooseLow,reflectLow_fix (le_of_not_gt hj)]
    rw [hfix] at h2 ⊢
    by_cases hxt : x < t
    · simp [chooseLow,hxt]
    by_cases hjq : q < j
    · by_cases hi : i < s
      · have hx' : lowerCut (flipOuter f) < reflectLow s x := by
          rw [← et,lt_reflectLow ht.le]
          exact lt_of_le_of_ne (le_of_not_gt hxt) hx.symm
        have hj' : lowerCut f < j := eq ▸ hjq
        have hi' : chooseLow s t x i < s := by simpa [chooseLow,hxt] using hi
        exact iff_of_true (h1.high hx' hi' hj') (h2.high hx'
          (by simp [hjq,(reflectLow_lt le_rfl _).mpr hi]) hj')
      · simp [chooseLow,reflectLow_fix (le_of_not_gt hi)]
    · simp [chooseLow,hxt,hjq]

private theorem couple_second {x i j y t q : I}
    (hq : s < q) (eq : q = lowerCut f) (hj : j ≠ q)
    (h1 : MarkGood f s (reflectLow s i,chooseLow s t i j,y))
    (h2 : MarkGood f s (if x < t ∨ q < j then reflectLow s i else i,chooseLow s t i j,y)) :
    f (reflectLow s i,chooseLow s t i j,y) = true ↔
    f (if x < t ∨ q < j then reflectLow s i else i,chooseLow s t i j,y) = true := by
  by_cases h : x < t ∨ q < j
  · rw [ite_eq_left h]
  rw [ite_eq_right h] at h2 ⊢
  rcases lt_or_ge i s with hi|hi
  · have hjq := lt_of_le_of_ne (le_of_not_gt fun h' => h (Or.inr h')) hj
    have hc : chooseLow s t i j < lowerCut f := by
      rw [← eq,chooseLow]
      split
      · exact (reflectLow_lt hq.le _).mpr hjq
      · exact hjq
    exact (h1.first hc ((reflectLow_lt le_rfl _).mpr hi)).trans (h2.first hc hi).symm
  · rw [reflectLow_fix hi]

theorem left_projection : MeasurePreserving Tree.left volume volume :=
  (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod measurePreserving_fst)

theorem marked_both (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hg : ∀ᵐ p : T, MarkGood f s p) :
    both (event (reflected f s)) =ᵐ[volume]
      markQuad s (lowerCut (flipOuter f)) (lowerCut f) ⁻¹' both (event f) := by
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have ht : s < t := hs.trans_lt a.cuts.2.2.2.1
  have hq : s < q := hs.trans_lt a.cuts.2.2.1
  have mp := markQuad_pres s t q hq.le
  have mt := markTriple_pres s t
  have rp : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
  have p1 : MeasurePreserving (Prod.fst : Tree.Quad → I) volume volume := measurePreserving_fst
  have p3 : MeasurePreserving (fun p : Tree.Quad => p.2.2.1) volume volume :=
    measurePreserving_fst.comp (measurePreserving_snd.comp rp)
  filter_upwards [(mt.comp left_projection).quasiMeasurePreserving.tendsto_ae.eventually hg,
    (mt.comp rp).quasiMeasurePreserving.tendsto_ae.eventually hg,
    (left_projection.comp mp).quasiMeasurePreserving.tendsto_ae.eventually hg,
    (rp.comp mp).quasiMeasurePreserving.tendsto_ae.eventually hg,
    p1.quasiMeasurePreserving.tendsto_ae.eventually (Measure.ae_ne volume t),
    p3.quasiMeasurePreserving.tendsto_ae.eventually (Measure.ae_ne volume q)]
    with p h1 h2 h1' h2' hx hj
  exact and_congr
    (couple_first (i := p.2.1) (j := p.2.2.1) ht hq rfl rfl hx h1 h1')
    (couple_second (x := p.1) (i := p.2.1) (t := t) (y := p.2.2.2) hq rfl hj h2 h2')

theorem reflected_product_zero (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hhigh : ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true) :
    ∀ᵐ p : Tree.Quad, p.1 < s ∨ p.2.2.2 < s → p ∉ both (event (reflected f s)) := by
  have hg := markGood_ae a hs hhigh
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have hq : s < q := hs.trans_lt a.cuts.2.2.1
  have mp := markQuad_pres s t q hq.le
  have rp : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
  filter_upwards [marked_both a hs hg,
    (rp.comp mp).quasiMeasurePreserving.tendsto_ae.eventually (first_product_zero a.alt a.response),
    (left_projection.comp mp).quasiMeasurePreserving.tendsto_ae.eventually
      (last_product_zero a.alt a.response)] with p he h1 h2
  intro hi h
  have hh : markQuad s t q p ∈ both (event f) := he.mp h
  rcases hi with h|h
  · have h' : (reflectLow s p.1:ℝ) < 1-τ := by
      rw [← hs]
      exact (reflectLow_lt le_rfl _).mpr h
    exact h1 _ h' hh.1 hh.2
  · exact h2 _ ((show (p.2.2.2:ℝ) < s from h).trans_eq hs) hh.2 hh.1

theorem marked_product_zero (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hhigh : ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true) :
    ∀ᵐ p : Q, ((p 0:ℝ) < 1-τ ∨ (p 3:ℝ) < 1-τ) →
      ¬ (reflected f s (p 0,p 1,p 2) = true ∧ reflected f s (p 1,p 2,p 3) = true) := by
  filter_upwards [order4_pres.quasiMeasurePreserving.tendsto_ae.eventually
    (reflected_product_zero a hs hhigh)] with p hp
  rw [← hs]
  exact hp

theorem marked_pairs (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hg : ∀ᵐ p : T, MarkGood f s p) :
    ∀ᵐ p : T, p.2.1 < s →
      (p.1 < s → (reflected f s p = true ↔ upperTrace f (reflectLow s p.2.1) < p.2.2)) ∧
      (p.2.2 < s → (reflected f s p = true ↔ upperTrace (flipOuter f) p.2.1 < p.1)) := by
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have ht : s < t := hs.trans_lt a.cuts.2.2.2.1
  have hq : s < q := hs.trans_lt a.cuts.2.2.1
  filter_upwards [(markTriple_pres s t).quasiMeasurePreserving.tendsto_ae.eventually hg,hg]
    with p he hp
  intro hi
  have hc : chooseLow s t p.1 p.2.1 < s := by
    rw [chooseLow]
    split
    · exact (reflectLow_lt le_rfl _).mpr hi
    · exact hi
  constructor
  · intro hx
    have hh := he.first (hc.trans hq) ((reflectLow_lt le_rfl _).mpr hx)
    change reflected f s p = true ↔ upperTrace f (chooseLow s t p.1 p.2.1) < p.2.2 at hh
    rwa [chooseLow,ite_eq_left (hx.trans ht)] at hh
  · intro hy
    refine (he.last (hc.trans ht) hy).trans ?_
    change upperTrace (flipOuter f) (chooseLow s t p.1 p.2.1) < reflectLow s p.1 ↔ _
    by_cases hx : p.1 < t
    · have h1 : t ≤ upperTrace (flipOuter f) (chooseLow s t p.1 p.2.1) :=
        lowerCut_le_upperTrace _ he.center
      have h2 : t ≤ upperTrace (flipOuter f) p.2.1 := lowerCut_le_upperTrace _ hp.center
      exact iff_of_false (((reflectLow_lt ht.le _).mpr hx).trans_le h1).not_gt (hx.trans_le h2).not_gt
    · rw [reflectLow_fix (ht.le.trans (le_of_not_gt hx)),chooseLow,ite_eq_right hx]

theorem reflected_law (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hhigh : ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true) :
    Measurable (reflected f s) ∧ M (event (reflected f s)) = M (event f) ∧
    J (event (reflected f s)) = J (event f) ∧
    (∀ᵐ p : Q, ((p 0:ℝ) < 1-τ ∨ (p 3:ℝ) < 1-τ) →
      ¬ (reflected f s (p 0,p 1,p 2) = true ∧ reflected f s (p 1,p 2,p 3) = true)) ∧
    (∀ᵐ p : T, p.1 < s → p.2.2 < s → reflected f s p ≠ true) ∧
    (∀ᵐ p : T, p.2.1 < s →
      (p.1 < s → (reflected f s p = true ↔ upperTrace f (reflectLow s p.2.1) < p.2.2)) ∧
      (p.2.2 < s → (reflected f s p = true ↔ upperTrace (flipOuter f) p.2.1 < p.1))) := by
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have hq : s < q := hs.trans_lt a.cuts.2.2.1
  have hg := markGood_ae a hs hhigh
  have mp := markTriple_pres s t
  exact ⟨a.meas.comp mp.measurable,
    mp.measureReal_preimage (event_meas a.meas).nullMeasurableSet,
    (measureReal_congr (marked_both a hs hg)).trans
      ((markQuad_pres s t q hq.le).measureReal_preimage
        (both_meas (event_meas a.meas)).nullMeasurableSet),
    marked_product_zero a hs hhigh,by
      filter_upwards [mp.quasiMeasurePreserving.tendsto_ae.eventually hg] with p hp
      intro hx hy h
      have hh := threshold_pos a.alt hp.center h
      exact hh.ne' (a.cuts.2.2.2.2.2.1 _ _
        (show (reflectLow s p.1:ℝ) < 1-τ by
          rw [← hs]
          exact (reflectLow_lt le_rfl _).mpr hx) (hy.trans hq)),
    marked_pairs a hs hg⟩

#print axioms reflected_law
end Colouring.Continuum
