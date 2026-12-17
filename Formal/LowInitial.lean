module

public import LowConcentration

@[expose] public section


/-! P12. Concentration and monotonicity identify the actual low
spectators. This uses the given rule, with no change of representative. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow

variable {f : Rule} {s i : I} (h : FlatLow f s)
include h

theorem observer (hi : i < s) (he : f =ᵐ[volume] test f s i) :
    ∀ᵐ p:T, p.1<s → (f p = true ↔ p.2.1 < lowerTrace f p.2.2) := by
  have hn : ∀ᵐ p : I × I, p.1 ≠ lowerTrace f p.2 := by
    have hm : MeasurableSet {p : I × I | p.1 ≠ lowerTrace f p.2} :=
      (measurableSet_eq_fun measurable_fst ((lowerTrace_mono h.alt).measurable.comp
        measurable_snd)).compl
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm,Measure.ae_ae_comm hm]
    exact Eventually.of_forall fun x => volume.ae_ne (lowerTrace f x)
  have mp : MeasurePreserving (Prod.swap : (I × I) × I → T) volume volume :=
    Measure.measurePreserving_swap
  have hh := mp.quasiMeasurePreserving.ae he
  rw [Measure.volume_eq_prod] at hh
  have ms : MeasurePreserving (Prod.snd : T → I × I) volume volume := measurePreserving_snd
  have mf : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  filter_upwards [ms.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hh),
    ms.quasiMeasurePreserving.ae hn,he,mf.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hne he' hn'
  intro hs
  constructor
  · intro hb
    refine lt_of_le_of_ne (le_iInf fun z => le_iInf fun hz => ?_) hne
    obtain ⟨r,hr,hr'⟩ := low_hit (lt_min h.pos hz) hp
    have he'' : f (r,p.2) = test f s i (r,p.2) := hr'
    have h₁ : f (r,p.2) = true := by
      rw [he'',← hb,he']
      simp only [test,plug,hi,hs,(lt_min_iff.mp hr.2).1,and_self,ite_true]
    exact threshold_of_bit h.alt
      (Bool.le_iff_imp.mp (h.alt (lt_min_iff.mp hr.2).2.le le_rfl le_rfl) h₁)
  intro hb
  exact bit_of_lt h.alt (hb.trans_le (iInf_le_of_le p.1
    (iInf_le_of_le (lt_of_le_of_ne p.1.2.1 hn'.symm) le_rfl)))

theorem initial (ht : lowerCut (flipOuter f) ≤ lowerCut f) : Initial f s := by
  obtain ⟨j,hj,hp⟩ := low_hit h.pos (h.test_min ht)
  have he := h.same_test ht (show Good f s j from ⟨hj.1,hj.2,hp⟩)
  have hr : flipOuter f =ᵐ[volume] test (flipOuter f) s j := reverse_outer.quasiMeasurePreserving.ae he
  refine ⟨⟨h.meas,h.alt,h.opt,ht⟩,h.pos,h.leR,?_,h.observer hj.2 he,
    reverse_outer.quasiMeasurePreserving.ae (h.flip.observer hj.2 hr),?_⟩
  · filter_upwards [h.flat,h.flat'] with x hx hx' hs
    exact ⟨hx hs,hx' hs⟩
  filter_upwards [he,h.low_center (show Good f s j from ⟨hj.1,hj.2,hp⟩)] with p hu hv hs
  rw [hu,hv hs]

#print axioms initial
end Colouring.Continuum.FlatLow
