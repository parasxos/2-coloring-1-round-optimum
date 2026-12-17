module

public import StrictKernelFinal
public import TreeTerminalActive
public import StrictEqualRoot

@[expose] public section


/-! P11. On a one-sided flat interval S the second occurrence of
a low rank in an adjacent pair cannot change the incoming section.
This uses both the terminal floor and the no-interior-tie theorem. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

variable {f : Rule} {s m : I}
open ZPlateau

lemma spectator (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ y, y < lowerCut f → ∀ x : I, 0 < x →
      (∀ z, upperTrace f y < z → f (x,y,z) = true) ∧ 1-(upperTrace f y:ℝ) ≤ D f x y := by
  filter_upwards [weight_bounds hf ha h] with y hy
  intro l x hx
  have he : ∀ z, upperTrace f y < z → f (x,y,z) = true := by
    intro z hz
    refine left_bit hf ha hx ?_
    rw [hy.2 l]
    exact sub_lt_sub_left (show (upperTrace f y:ℝ) < z from hz) _
  refine ⟨he,?_⟩
  have e := measureReal_mono (μ:=volume) (show Ioi (upperTrace f y) ⊆ {z | f (x,y,z) = true}
    from fun _ h => he _ h)
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f _).2.2)] at e

namespace Low
variable (h : Low f s m)
include h

lemma le_cut : s ≤ lowerCut (flipOuter f) :=
  h.short.trans (show σ m ≤ lowerCut (flipOuter f) from h.term.low)

lemma out_ceiling :
    ∀ᵐ i, i < s → ∀ y : I, 0 < y → D f i y ≤ upperCut (flipOuter f) := by
  have hp := h.term.sel.lower_sign
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp,h.bound] with i hi hb
  intro hs y hy
  have he : {z | f (i,y,z) = true} ≤ᵐ[volume] Ici (bRank f) := by
    filter_upwards [hi,h.before] with z hz hz'
    intro ht
    change bRank f ≤ z
    apply le_of_not_gt
    intro he
    have hu := (hz (hs.trans_le h.le_cut)
      (show (z:ℝ) < q f from (show (z:ℝ) < bCut f from he).trans h.right)).mp
      (threshold_pos h.term.sel.alt hy ht)
    linarith only [hu,hb hs,hz' he]
  have e := len_ae he
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (bRank f).2.2)] at e
  exact e.trans_eq (sub_sub_cancel _ _)

lemma in_floor_cut :
    ∀ᵐ p : P, (m:ℝ) < D f p.1 p.2 → N f p.1 p.2 ≤ 1 - (upperTrace (flipOuter f) p.1:ℝ) := by
  have hi : ∀ᵐ p : P, N f p.1 p.2 = 0 ∨ 1-(m:ℝ) ≤ N f p.1 p.2 := h.term.incoming_floor
  have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae hi
  rw [Measure.volume_eq_prod] at he
  filter_upwards [prior_response h.term.sel.min h.term.sel.meas,
    measurePreserving_fst.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod he)] with p hp hi
  intro hd
  have hh : {z | f (z,p) = true} ≤ᵐ[volume] Ici (upperTrace (flipOuter f) p.1) := by
    filter_upwards [hp,hi] with z hz hz'
    intro hu
    have hv : N f z p.1 + D f p.1 p.2 < 1 := hz.mp hu
    have hn : N f z p.1 = 0 := Or.resolve_right hz' (by
      change ¬1-(m:ℝ) ≤ N f z p.1
      linarith only [hv,hd])
    exact le_of_outDeg_zero (flipOuter_alt h.term.sel.alt) hn
  have e := len_ae hh
  rwa [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace _ _).2.2)] at e

lemma fill :
    ∀ᵐ p : P, p.2 < s → 0 < N f p.1 p.2 → N f p.1 p.2 ≤ bCut f →
      p.2 ≤ lowerTrace (flipOuter f) p.1 := by
  have mp : MeasurePreserving (fun p : P × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae (endpoint_ties h.term.sel.meas h.term.sel.alt h.term.sel.best)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,after_response h.term.sel.min h.term.sel.meas,
    measurePreserving_snd.quasiMeasurePreserving.ae h.out_ceiling] with p ht hr hc
  intro hl hn hb
  apply le_lowerTrace_of_inDeg_one (flipOuter_alt h.term.sel.alt)
  change volume.real {y | f (p.1,p.2,y) = true} = 1
  have hv : {y | f (p.1,p.2,y) = true} =ᵐ[volume] univ := by
    filter_upwards [ht,hr,volume.ae_ne (0:I)] with y hy hy' hn'
    refine iff_of_true (hy'.mpr ?_) (mem_univ _)
    change N f p.1 p.2 + D f p.2 y < 1
    have hu := hc hl y (lt_of_le_of_ne y.2.1 hn'.symm)
    unfold bCut at hb
    refine lt_of_le_of_ne (by linarith only [hb,hu]) ?_
    intro e
    have eh : N f p.1 p.2 = 1 ∨ N f p.1 p.2 = 0 := (hy e).imp And.left And.left
    rcases eh with he|he
    · have hq : q f ≤ 1 := (lowerCut f).2.2
      have hh := h.right
      unfold bCut at hh
      linarith only [hh,hq,hb,he]
    exact hn.ne' he
  rw [measureReal_congr hv,probReal_univ]

end Low
end Colouring.Continuum.Hessian
