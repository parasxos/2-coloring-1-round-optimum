module

public import TreeLowWeight

@[expose] public section


/-! F04. The first and last actions of the initial class. For either
exterior degree, a bit seen on this class persists for almost every
value of the same input. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

lemma past_spectator (a : CrossData f s τ) (ha : Removal.Flat (flipOuter f) s) :
    ∀ᵐ p : T, p.2.2 < s → (f p = true ↔
      p.2.1 < t f ∧ upperTrace (flipOuter f) p.2.1 < p.1) := by
  filter_upwards [a.last,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (ha.and (volume.ae_ne (0:I)))),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (t f))),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae (volume.ae_ne (1:I))]
    with p hp hf hi hx
  intro hs
  rcases hi.lt_or_gt with he|he
  · rw [hp he hs,and_iff_right he]
  · have e : f p ≠ true := by
      intro h
      have hy : p.1 < 1 := lt_of_le_of_ne p.1.2.2 hx
      have h' : p.2.1 ≤ threshold (flipOuter f) (p.2.2,p.1) :=
        threshold_of_bit (flipOuter_alt a.alt) (show flipOuter f (p.2.2,p.2.1,p.1) = true from h)
      have h'' := h'.trans (threshold_le_upperTrace _ _ hy)
      exact he.not_ge (h''.trans_eq (hf.1 (lt_of_le_of_ne p.2.2.2.1 hf.2.symm) hs))
    exact iff_of_false e (fun h => he.not_ge h.1.le)

lemma first_action (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.1 < s → (f p = true ↔ p.2.1 < q f ∧ upperTrace f p.2.1 < p.2.2) :=
  reverse_outer.quasiMeasurePreserving.ae (past_spectator (cross_data a hs).2 (cross_data a hs).1.flat)

lemma first_full (a : CrossData f s τ)
    (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hb : ∀ x y : I, (x:ℝ) < 1-τ → y < q f → threshold f (x,y) = 0) :
    ∀ᵐ p : T, p.2.1 < q f → upperTrace f p.2.1 < p.2.2 → f p = true := by
  have he : ∀ᵐ p : I × I, p.1 < q f → upperTrace f p.1 < p.2 → p ∈ leftLow f := by
    have hm : MeasurableSet {p : I × I | p.1 < q f → upperTrace f p.1 < p.2 → p ∈ leftLow f} :=
      (measurableSet_lt measurable_fst measurable_const).imp
        ((measurableSet_lt (f:=fun p : I × I => upperTrace f p.1) (g:=Prod.snd)
          ((upperTrace_mono a.alt).measurable.comp measurable_fst) measurable_snd).imp
          (leftLow_meas a.meas a.alt))
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [low_spectator a.alt ht hu hb hr] with i hi
    filter_upwards [hi] with y hy
    intro h he'
    exact (hy h).1.mpr he'
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae he,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae (volume.ae_ne (0:I))]
    with p hp hx
  exact fun hi hy => (hp hi hy).2 p.1 (lt_of_le_of_ne p.1.2.1 hx.symm)

lemma first_full_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.2.1 < q f → upperTrace f p.2.1 < p.2.2 → f p = true :=
  first_full (cross_data a hs).1 a.pos a.lt (a.no_ties.and a.response) a.cuts.2.2.2.2.2.1

lemma last_full_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.2.1 < t f → upperTrace (flipOuter f) p.2.1 < p.1 → f p = true :=
  reverse_outer.quasiMeasurePreserving.ae (first_full (cross_data a hs).2 a.pos a.lt
    (flipOuter_strict (a.no_ties.and a.response)) (fun _ _ hx hy => a.cuts.2.2.2.2.2.2 _ _ hy hx))

lemma first_flat (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.2.1 < s → upperTrace f p.2.1 = q f := by
  have hh : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [hh.quasiMeasurePreserving.ae ((cross_data a hs).1.flat.and
    (volume.ae_ne (0:I)))] with p hp
  exact hp.1 (lt_of_le_of_ne p.2.1.2.1 hp.2.symm)

lemma last_flat (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.2.1 < s → upperTrace (flipOuter f) p.2.1 = t f := by
  have hh : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [hh.quasiMeasurePreserving.ae ((cross_data a hs).2.flat.and
    (volume.ae_ne (0:I)))] with p hp
  exact hp.1 (lt_of_le_of_ne p.2.1.2.1 hp.2.symm)

lemma exL_full (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.2 ∈ exL f s → f p = true := by
  filter_upwards [first_flat a hs,first_full_ae a hs] with p hp he
  rintro (⟨hi,hy⟩|⟨_,hi,_,hy⟩)
  · exact he ((hi.trans (t_above a hs)).trans_le a.orient) ((hp hi).trans_lt hy)
  exact he hi hy

lemma exR_full (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, (p.1,p.2.1) ∈ exR f s → f p = true := by
  filter_upwards [last_flat a hs,last_full_ae a hs] with p hp he
  rintro ⟨hx,hi⟩
  exact he (lt_trans hi (t_above a hs)) ((hp hi).trans_lt hx)

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.exL_full
#print axioms Colouring.Continuum.Collapse.exR_full
