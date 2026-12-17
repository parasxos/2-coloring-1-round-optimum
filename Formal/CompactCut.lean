module

public import Compact

@[expose] public section


/-! Exact threshold representation of an alternating rule up to a null set. -/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Continuum

def threshold (f : Rule) (p : I × I) : I := mass (fun b => f (p.1,b,p.2))

theorem threshold_meas {f : Rule} (hf : Measurable f) : Measurable (threshold f) :=
  mass_meas (f := fun p : I × I => fun b => f (p.1,b,p.2))
    (hf.comp (show Measurable (fun x : (I × I) × I => (x.1.1,x.2,x.1.2)) by fun_prop))

theorem threshold_mono {f : Rule} (ha : Alternating f) : Monotone (threshold f) :=
  fun _ _ h => mass_mono (fun _ => ha h.1 le_rfl h.2)

private theorem anti_ae (g : I → Bool) (hg : Antitone g) :
    ∀ᵐ b : I, g b = lo g b := by
  have hn : ∀ᵐ b : I, b ≠ mass g := by rw [ae_iff]; simp
  filter_upwards [hn] with b hb
  rcases lt_or_gt_of_ne hb with h | h
  · rw [lo, ite_eq_left h]
    by_contra he
    have hu : {x | g x = true} ⊆ Iic b := by
      intro x hx
      exact le_of_not_gt fun h' => he (Bool.le_iff_imp.mp (hg h'.le) hx)
    have h' := measureReal_mono (μ := volume) hu
    rw [measureReal_def volume (Iic b), unitInterval.volume_Iic,
      ENNReal.toReal_ofReal b.2.1] at h'
    exact h.not_ge h'
  · rw [lo, ite_eq_right h.not_gt]
    cases he : g b with
    | false => rfl
    | true =>
      have hl : Iic b ⊆ {x | g x = true} :=
        fun _ hx => Bool.le_iff_imp.mp (hg hx) he
      have h' := measureReal_mono (μ := volume) hl
      rw [measureReal_def volume (Iic b), unitInterval.volume_Iic,
        ENNReal.toReal_ofReal b.2.1] at h'
      exact False.elim (h.not_ge h')

theorem threshold_ae {f : Rule} (hf : Measurable f) (ha : Alternating f) :
    f =ᵐ[volume] (fun p => if p.2.1 < threshold f (p.1,p.2.2) then true else false) := by
  change ∀ᵐ p : I × I × I, f p = middle f p
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf (middle_meas hf))]
  filter_upwards with a
  have hswap : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have h : ∀ᵐ p : I × I, f (a,p.2,p.1) = middle f (a,p.2,p.1) := by
    have hm : Measurable (fun p : I × I => (a,p.2,p.1)) := by fun_prop
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (p := fun p : I × I => f (a,p.2,p.1) = middle f (a,p.2,p.1))
      (measurableSet_eq_fun (hf.comp hm) ((middle_meas hf).comp hm))]
    filter_upwards with c
    exact anti_ae (fun b => f (a,b,c)) (fun _ _ h => ha le_rfl h le_rfl)
  exact hswap.quasiMeasurePreserving.tendsto_ae.eventually h

end Colouring.Continuum

#print axioms Colouring.Continuum.threshold_ae
