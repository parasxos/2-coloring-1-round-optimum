module

public import StrictLowPin

@[expose] public section


/-! Exact incoming action and charge for two low labels. The incoming
action at the pair is already its limit as the second label goes to zero. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian.Low
open ZPlateau
variable {f : Rule} {s m : I} (h : Low f s m)
include h

lemma tsmall : s < lowerCut f := h.le_cut.trans_lt (show lowerCut (flipOuter f) < lowerCut f from h.less)

lemma zero_col : ∀ᵐ p : P, p.1 < lowerCut (flipOuter f) → p.2 < s → threshold f p = 0 := by
  filter_upwards [h.term.sel.lower_sign,measurePreserving_snd.quasiMeasurePreserving.ae h.flat,
    measurePreserving_fst.quasiMeasurePreserving.ae h.dualCap] with p hp hr hv
  intro l r
  refine le_antisymm ?_ (threshold f p).2.1
  apply le_of_not_gt
  intro hh
  have he := (hp l (r.trans h.tsmall)).mp hh
  rw [hr r] at he
  unfold q at *
  linarith only [he,hv l]

lemma pin : ∀ᵐ p : P, p.2 < s → ∀ y : I, y < s → f (p.1,p.2,y) = true →
    upperTrace (flipOuter f) p.2 ≤ p.1 := by
  have hm := h.zero_col
  rw [Measure.volume_eq_prod] at hm
  have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have hp := mp.quasiMeasurePreserving.ae (trace_pair (flipOuter_meas h.term.sel.meas)
    (flipOuter_alt h.term.sel.alt) (flipOuter_minimal h.term.sel.meas h.term.sel.min))
  filter_upwards [h.fill,h.in_floor_cut,measurePreserving_fst.quasiMeasurePreserving.ae h.after,
    measurePreserving_fst.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hm),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I)),hp,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter f))),
    Terminal.graph_null (lowerTrace_mono (flipOuter_alt h.term.sel.alt)).measurable]
    with p hf hc ha hz hn ht hu hh
  intro l y hy he
  have hv : lowerCut (flipOuter f) < p.1 := by
    refine lt_of_le_of_ne (le_of_not_gt fun hw => ?_) hu.symm
    obtain ⟨z,hz',hz'',hz₀⟩ := regular_between y.2.1 (show (y:ℝ) < s from hy) s.2.2 hz
    exact (threshold_pos h.term.sel.alt (lt_of_le_of_ne p.2.2.1 hn.symm)
      (Bool.le_iff_imp.mp (h.term.sel.alt le_rfl le_rfl (show y ≤ z from hz'.le)) he)).ne'
        (hz₀ hw hz'')
  have hy' : (y:ℝ) < 1-(m:ℝ) := hy.trans_le h.short
  have hy₀ : y < 1 := show (y:ℝ) < 1 from hy'.trans_le (sub_le_self _ m.2.1)
  have hd : (m:ℝ) < D f p.1 p.2 := (lt_sub_comm.mp hy').trans_le
    (outDeg_lower h.term.sel.alt hy₀ he)
  have hb : N f p.1 p.2 ≤ bCut f := (hc hd).trans (sub_le_sub_left (ha hv) _)
  rcases (show 0 ≤ N f p.1 p.2 from measureReal_nonneg).eq_or_lt with h₀|h₀
  · exact le_of_outDeg_zero (flipOuter_alt h.term.sel.alt) h₀.symm
  exact ht.1 (lt_of_le_of_ne (hf l h₀ hb) hh)

lemma incoming : ∀ᵐ x, x < s → ∀ y : I, 0 < y → y < s →
    N f x y = 1 - (upperTrace (flipOuter f) x:ℝ) ∧ charge (flipOuter f) y x = 0 := by
  have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae h.pin
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,
    spectator (flipOuter_meas h.term.sel.meas) (flipOuter_alt h.term.sel.alt)
      (flipOuter_minimal h.term.sel.meas h.term.sel.min)] with x he hx
  intro l y hy hy'
  constructor
  · have hs : {z | f (z,x,y) = true} ≤ᵐ[volume] Ici (upperTrace (flipOuter f) x) :=
      he.mono fun z hz hu => hz l y hy' hu
    have hu := len_ae hs
    rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace _ _).2.2)] at hu
    exact le_antisymm hu (hx (l.trans_le h.le_cut) y hy).2
  unfold charge
  apply integral_eq_zero_of_ae
  filter_upwards [he,volume.ae_ne (upperTrace (flipOuter f) x)] with z hz hn
  by_cases hh : f (z,x,y) = true
  · exact mul_eq_zero_of_right _ (after_zero_above (flipOuter_alt h.term.sel.alt)
      (lt_of_le_of_ne (hz l y hy' hh) hn.symm) 0)
  have h₀ : W (flipOuter f) y x z = 0 :=
    indicator_of_notMem (show (y,x,z) ∉ event (flipOuter f) from hh) _
  exact mul_eq_zero_of_left h₀ _

#print axioms incoming
end Colouring.Continuum.Hessian.Low
