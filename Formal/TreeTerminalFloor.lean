module

public import StrictTerminal

@[expose] public section


/-! A positive monotone section that is constant on the terminal
class contains that whole class up to null sets. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal


variable {f : Rule} {m : I}

private theorem floor {S : Set I} {P : Prop} (hu : IsUpperSet S) (hm : m < 1)
    (hp : ∀ᵐ z : I, m < z → (z ∈ S ↔ P)) :
    volume.real S = 0 ∨ 1-(m:ℝ) ≤ volume.real S := by
  by_cases h : P
  · right
    have hh := len_ae (show Ioi m ≤ᵐ[volume] S from hp.mono fun _ hz h' => (hz h').mpr h)
    rwa [measureReal_def volume (Ioi m),unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr m.2.2)] at hh
  left
  have he : S ⊆ {1} := by
    intro z hz
    by_contra hn
    have hz' : z < 1 := lt_of_le_of_ne z.2.2 hn
    obtain ⟨x,hx,hp'⟩ := high_hit (max_lt hm hz') hp
    exact h ((hp' ((max_lt_iff.mp hx.1).1)).mp (hu (max_lt_iff.mp hx.1).2.le hz))
  exact measureReal_mono_null he (by rw [measureReal_def,measure_singleton,ENNReal.toReal_zero])

theorem outgoing_floor (a : Terminal f m) :
    ∀ᵐ p : I×I, Tree.outgoing (event f) p = 0 ∨ 1-(m:ℝ) ≤ Tree.outgoing (event f) p := by
  have h : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have hr := h.quasiMeasurePreserving.ae a.bitR
  rw [Measure.volume_eq_prod] at hr
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with p hp
  exact floor (fun _ _ hz => Bool.le_iff_imp.mp (a.sel.alt le_rfl le_rfl hz))
    a.high (P := p.2 < upperTrace f p.1) hp

theorem incoming_floor (a : Terminal f m) :
    ∀ᵐ p : I×I, Tree.incoming (event f) p = 0 ∨ 1-(m:ℝ) ≤ Tree.incoming (event f) p := by
  have h : MeasurePreserving (Prod.swap : (I × I) × I → T) volume volume :=
    Measure.measurePreserving_swap
  have hr := h.quasiMeasurePreserving.ae a.bitL
  rw [Measure.volume_eq_prod] at hr
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with p hp
  exact floor (fun _ _ hz => Bool.le_iff_imp.mp (a.sel.alt hz le_rfl le_rfl))
    a.high (P := p.1 < upperTrace (flipOuter f) p.2) hp

#print axioms outgoing_floor
#print axioms incoming_floor

end Colouring.Continuum.Terminal
