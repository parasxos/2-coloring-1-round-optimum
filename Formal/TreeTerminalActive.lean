module

public import TreeTerminalFloor
public import TreeProjection

@[expose] public section


/-! P10. The next outgoing degree, rather than the adjacent one,
vanishes after a low entering rank on a terminal row. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ZPlateau

variable {f : Rule} {m : I}

theorem next_zero (a : Terminal f m) :
    ∀ᵐ p : I×I, upperCut f < (p.2:ℝ) → (m:ℝ) < inDeg f p → (outDeg f p:ℝ) = 0 := by
  have hh : ∀ᵐ p : I×I, (outDeg f p:ℝ) = 0 ∨ 1-(m:ℝ) ≤ outDeg f p := a.outgoing_floor
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [after_response a.sel.min a.sel.meas,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (Measure.ae_ae_of_ae_prod hh)] with p hp he
  intro hl hi
  apply (measureReal_eq_zero_iff (measure_ne_top volume {z | f (p.1,p.2,z) = true})).mpr
  have hf : ∀ᵐ z : I, f (p.1,p.2,z) ≠ true := by
    filter_upwards [hp,he,volume.ae_ne (1:I)] with z hz hz' hn
    intro ht
    have hu := hz.mp ht
    have h₀ : (outDeg f (p.2,z):ℝ) = 0 := hz'.resolve_right (by
      linarith only [hu,hi])
    have h₁ := le_of_outDeg_zero a.sel.alt h₀
    rw [upper_after_cut a.sel.alt hl] at h₁
    exact hn (le_antisymm z.2.2 h₁)
  rw [ae_iff] at hf
  simpa only [ne_eq,not_not] using hf

theorem beyond (a : Terminal f m) (hl : upperCut f < 1-t f) :
    ∀ᵐ y : I, lowerCut f < y → ∀ i z : I, i < σ m → f (i,y,z) = true →
      upperTrace f y ≤ z := by
  have hp := a.next_zero
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with y hy
  intro hq i z hi hz
  have hi' : (i:ℝ) < 1-(m:ℝ) := hi
  have hu : i < 1 := show (i:ℝ) < 1 from hi'.trans_le (sub_le_self _ m.2.1)
  have he : upperCut f < (upperTrace f y:ℝ) := hl.trans_le
    (exterior_trace a.sel.meas a.sel.alt a.sel.min hq)
  by_contra! h'
  let L : I := ⟨upperCut f,upperCut_box f⟩
  have hr : max z L < upperTrace f y := max_lt h' he
  have h₀ : volume (Ioo (max z L) (upperTrace f y)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)).ne'
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀ (ae_restrict_of_ae hy)
  have hx₀ : f (i,y,x) = true := Bool.le_iff_imp.mp
    (a.sel.alt le_rfl le_rfl (max_lt_iff.mp hx.1).1.le) hz
  have hn : (m:ℝ) < inDeg f (y,x) := by linarith only [hi',inDeg_lower a.sel.alt hu hx₀]
  exact hx.2.not_ge (le_of_outDeg_zero a.sel.alt (hx' (max_lt_iff.mp hx.1).2 hn))

theorem outgoing_bound (a : Terminal f m) (hl : upperCut f < 1-t f) :
    ∀ᵐ y : I, lowerCut f < y → ∀ i : I, i < σ m →
      (outDeg f (i,y):ℝ) ≤ 1 - (upperTrace f y:ℝ) ∧ (outDeg f (i,y):ℝ) ≤ t f := by
  filter_upwards [a.beyond hl] with y hy
  intro hq i hi
  have hs : {z | f (i,y,z) = true} ⊆ Ici (upperTrace f y) := fun z hz => hy hq i z hi hz
  have hm := measureReal_mono (μ:=volume) hs
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f y).2.2)] at hm
  exact ⟨hm,hm.trans (sub_le_comm.mp (exterior_trace a.sel.meas a.sel.alt a.sel.min hq))⟩

theorem active_ceiling (a : Terminal f m) (hl : upperCut f < 1-t f)
    {i : I} (hi : i < σ m) : (upperTrace f i:ℝ) ≤ upperCut f := by
  by_contra! he
  let L : I := ⟨upperCut f,upperCut_box f⟩
  have h₀ : volume (Ioo L (upperTrace f i)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr he)).ne'
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀
    (ae_restrict_of_ae (a.outgoing_bound hl))
  have hq : lowerCut f < y := lt_of_le_of_lt (show lowerCut f ≤ L from
    upper_cut_ge a.sel.meas a.sel.alt a.sel.min) hy.1
  have hh := (hy' hq i hi).1
  rw [upper_after_cut a.sel.alt (show upperCut f < (y:ℝ) from hy.1)] at hh
  have hz : (outDeg f (i,y):ℝ) = 0 := le_antisymm
    (by simpa using hh) (outDeg f (i,y)).2.1
  exact hy.2.not_ge (le_of_outDeg_zero a.sel.alt hz)

#print axioms active_ceiling
end Colouring.Continuum.Terminal
