module

public import SharpEta
public import TreeCollapseLow

@[expose] public section


/-! On the extra strip, the ordered comparison forces spectator
action for every low input outside the short exceptional set. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ σ₀ : ℝ}

theorem Onset.extra_spectator (o : Onset τ f) (hσ : 0 < σ₀)
    (hgap : let q := (lowerCut f:ℝ)
            let t := (lowerCut (flipOuter f):ℝ)
            let d := 1-τ
            let h := t-d
            let c := q-d
            let B := area (flipOuter f)
            0 ≤ d*h-q*B/d-c*σ₀-(max (σ₀-(q-t)) 0)^2/4) :
    ∀ᵐ p : I × I, p.1 < lowerCut (flipOuter f) → lowerCut (flipOuter f) ≤ p.2 →
      p.2 < lowerCut f → 0 < width f p.2 → width (flipOuter f) p.1 ≤ σ₀ →
      Tree.outgoing (event f) p = wL f p.2 := by
  have mp : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have hr := mp.quasiMeasurePreserving.ae o.response
  have hy := o.extra_outgoing hσ hgap
  rw [Measure.volume_eq_prod] at hr hy
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have hz : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  filter_upwards [Measure.ae_ae_of_ae_prod hr, hz.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hy), hz.quasiMeasurePreserving.ae o.inverse_widths.1,
    hx.quasiMeasurePreserving.ae (volume.ae_ne (0:I))] with p hp hY hi hx'
  intro _ h₁ h₂ h₃ h₄
  have h₀ : (0:I) < p.1 := lt_of_le_of_ne (show (0:I) ≤ p.1 from p.1.2.1) hx'.symm
  have h₀' : (0:I) < p.2 :=
    lt_of_lt_of_le ((sub_pos.mpr o.lt).trans o.cuts.2.2.2.1) h₁
  have hn := Collapse.wR_below o.meas o.alt h₀' p.1
  rw [wR_eq] at hn
  have hw := hi h₂
  rw [hw] at h₃
  have hq : lowerCut f < upperTrace f p.2 := (sub_pos.mp h₃ : (lowerCut f:ℝ) < upperTrace f p.2)
  apply le_antisymm _ (Collapse.wL_below o.meas o.alt h₀ p.2)
  have he : {w | (p.1,p.2,w) ∈ event f} ⊆ Ici (upperTrace f p.2) := by
    intro w h
    by_contra hw'
    have hlt : w < upperTrace f p.2 := lt_of_not_ge hw'
    have hne : volume (Ioo (max w (lowerCut f)) (upperTrace f p.2)) ≠ 0 := by
      rw [unitInterval.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hlt hq))).ne'
    obtain ⟨y,⟨hy₁,hy₂⟩,h₅,h₆⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae (hp.and hY))
    have h₇ := h₆ h₁ h₂ ((le_max_right _ _).trans_lt hy₁) hy₂
    have h₈ : Collapse.n f p + Tree.outgoing (event f) (p.2,y) < τ :=
      h₅.mp (Bool.le_iff_imp.mp (o.alt le_rfl le_rfl ((le_max_left _ _).trans hy₁.le)) h)
    unfold width at h₄
    linarith only [hn,h₄,h₇,h₈]
  have hb := measureReal_mono (μ := volume) he
  rw [measureReal_def volume (Ici (upperTrace f p.2)),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f p.2).2.2)] at hb
  apply hb.trans
  unfold width at hw
  linarith only [hw]

#print axioms Onset.extra_spectator
end Colouring.Continuum
