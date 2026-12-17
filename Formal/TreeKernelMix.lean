module

public import TreeKernelEdge
public import TreeKernelMiss

@[expose] public section


/-! Bound on the cross term between the initial flat interval and the terminal type. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

theorem Low.mixed {f : Rule} {s m : I} (h : Low f s m) : mixed f s m := by
  let c := 4 + baseline f + baseline (flipOuter f)
  let a := h.term.sel
  have hm : MeasurableSet {p : I × I | m < p.1 → p.2 < s →
      F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2 ∈ Icc c (c + bCut f * V f p.2)} := by
    have hm₁ : Measurable (fun p : I × I => F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2) :=
      (((F₂_bd a.meas).meas.comp measurable_swap).add (F₂_bd a.meas).meas).add
        (measurable_const.mul ((m₁_bd a.meas).meas.comp measurable_snd))
    have hm₂ : Measurable (fun p : I × I => c + bCut f * V f p.2) :=
      measurable_const.add (measurable_const.mul ((measurable_subtype_coe.comp
        ((upperTrace_mono (flipOuter_alt a.alt)).measurable.comp measurable_snd)).sub
        measurable_const))
    exact (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_snd measurable_const).imp
        ((measurableSet_le measurable_const hm₁).inter (measurableSet_le hm₁ hm₂)))
  have he : ∀ᵐ p : I × I, m < p.1 → p.2 < s →
      F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2 ∈ Icc c (c + bCut f * V f p.2) := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [regular_high h.term] with y hy
    by_cases hn : m < y
    · obtain ⟨hl,hr⟩ := hy hn
      filter_upwards [hl.combo hr a.meas a.alt a.min,h.flat,h.bound,volume.ae_ne (0:I)]
        with x hx hq hv hp
      intro _ hs
      have hp' : (0:I) < x := lt_of_le_of_ne x.2.1 (Ne.symm hp)
      have ht : x < lowerCut (flipOuter f) :=
        (show (x:ℝ) < t f from (show (x:ℝ) < 1-(m:ℝ) from hs.trans_le h.short).trans_le h.term.low)
      have hq' : x < lowerCut f := ht.trans h.less
      have hL : q f ≤ upperCut f := upper_cut_ge a.meas a.alt a.min
      have hM : (upperTrace (flipOuter f) x:ℝ) ≤ upperCut (flipOuter f) := by
        have hb := h.right
        unfold bCut at hb
        linarith only [hv hs,hL,hb]
      have h₁ := hl.missing a.meas a.alt a.min hp' (c:=1)
        (Eventually.of_forall fun z _ => sub_le_self _ (upperTrace f z).2.1)
      have h₂ := hr.missing (flipOuter_meas a.meas) (flipOuter_alt a.alt)
        (flipOuter_minimal a.meas a.min) hp' (c:=bCut f)
        (h.after.mono fun _ hz h' => sub_le_sub_left (hz h') _)
      rw [hx hq' ht (by rw [hq hs]; exact hL) hM]
      rw [hq hs] at h₁
      change _ ∈ Icc _ (baseline f + 1*(q f-q f)) at h₁
      rw [sub_self,mul_zero,add_zero] at h₁
      change _ ∈ Icc _ (baseline (flipOuter f) + bCut f * V f x) at h₂
      unfold c
      exact ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩
    exact Eventually.of_forall fun _ h' => (hn h').elim
  exact ⟨c,((show MeasurePreserving (Prod.swap : I×I → I×I) volume volume from
    Measure.measurePreserving_swap).quasiMeasurePreserving.ae he).mono fun _ h' ha hb => h' hb ha⟩

#print axioms Low.mixed
end Colouring.Continuum.Hessian
