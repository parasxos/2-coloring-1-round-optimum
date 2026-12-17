module

public import ContactData
public import SharpSpectator

@[expose] public section


/-! C11 to C07. Two neighboring ranks in the first interval determine
the action by comparison of the third rank with the opposite cut. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ} {s : I}

private theorem first_pairs (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hs : (s:ℝ) = 1-τ) (hq : 1-τ < (lowerCut f:ℝ))
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hL : ∀ᵐ i : I, 0 < i → i < s → upperTrace f i = lowerCut f) :
    ∀ᵐ p : T, p.2.1 ≤ s → p.1 ≤ s → (f p = true ↔ lowerCut f < p.2.2) := by
  let P := fun p : T => p.2.1 ≤ s → p.1 ≤ s → (f p = true ↔ lowerCut f < p.2.2)
  have hm : MeasurableSet {p | P p} :=
    (measurableSet_le measurable_snd.fst measurable_const).imp
      ((measurableSet_le measurable_fst measurable_const).imp
        ((measurableSet_eq_fun hf measurable_const).iff
          (measurableSet_lt measurable_const measurable_snd.snd)))
  change ∀ᵐ p : T, P p
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [Measure.ae_ne volume (0:I),Measure.ae_ne volume s] with x hx hx'
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae
    (p := fun p : I × I => P (x,p)) (hm.preimage (measurable_const.prodMk measurable_id))]
  filter_upwards [Measure.ae_ne volume (0:I),Measure.ae_ne volume s,hL,
    low_spectator ha ht hu hb hr] with i hi hi' hl he
  filter_upwards [he] with y hy
  intro hi'' hx''
  have pi : 0 < i := lt_of_le_of_ne (show (0:I) ≤ i from i.2.1) hi.symm
  have px : 0 < x := lt_of_le_of_ne (show (0:I) ≤ x from x.2.1) hx.symm
  have iq : i < lowerCut f := lt_of_le_of_lt hi'' (show s < lowerCut f from hs.trans_lt hq)
  have dx : (x:ℝ) < 1-τ := (show (x:ℝ) < s from show x < s from lt_of_le_of_ne hx'' hx').trans_eq hs
  have he' := ((hy iq).2 x px dx).trans (hy iq).1
  rwa [hl pi (lt_of_le_of_ne hi'' hi')] at he'

theorem low_pairs (a : Onset τ f) {s : I} (hs : (s:ℝ) = 1-τ)
    (hL : ∀ᵐ i : I, 0 < i → i < s → upperTrace f i = lowerCut f)
    (hR : ∀ᵐ i : I, 0 < i → i < s → upperTrace (flipOuter f) i = lowerCut (flipOuter f)) :
    ∀ᵐ p : T, p.2.1 ≤ s →
      (p.1 ≤ s → (f p = true ↔ lowerCut f < p.2.2)) ∧
      (p.2.2 ≤ s → (f p = true ↔ lowerCut (flipOuter f) < p.1)) := by
  obtain ⟨_,_,hq,ht,_,hb,hb'⟩ := a.cuts
  have h := a.no_ties.and a.response
  have h1 := first_pairs a.meas a.alt a.pos a.lt h hs hq hb hL
  have h2 := first_pairs (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.pos a.lt
    (flipOuter_strict h) hs ht (fun x y hx hy => hb' y x hy hx) hR
  filter_upwards [h1,reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually h2] with p hp hp'
  exact fun hi => ⟨hp hi,hp' hi⟩

#print axioms low_pairs
end Colouring.Continuum
