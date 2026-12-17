module

public import SharpProjectionBand
public import SharpEtaTrial

@[expose] public section


/-! P06. A bottom interval with no incoming bits gives a uniformly
positive lower bound on every positive outgoing section. Only
the all-incoming ordered trial is needed. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule}

lemma zero_from_traces (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, (upperTrace f p.2:ℝ) + upperTrace (flipOuter f) p.1 < 1 →
      threshold f p = 0 := by
  filter_upwards [contour_excess hf ha h] with p hp
  intro hl
  by_contra hn
  have hb : B f p.1 p.2 = 1 :=
    indicator_of_mem (show (p.1,p.2) ∈ centerLow f from
      Or.inr (Or.inr (lt_of_le_of_ne (threshold f p).2.1 (Ne.symm hn)))) _
  rw [contour,hb,excessBottom,max_eq_left (by linarith only [hl] :
    0 ≤ 1 - (upperTrace f p.2:ℝ) - upperTrace (flipOuter f) p.1)] at hp
  linarith only [hp,hl]

lemma zero_column (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {b : ℝ} (hb : 0 ≤ b) {z : I} (hz : b < (z:ℝ))
    (hr : (upperTrace f z:ℝ) + lowerCut (flipOuter f) < 1) :
    ∃ δ y : I, 0 < δ ∧ b < (y:ℝ) ∧ y < z ∧ threshold f (δ,y) = 0 := by
  have h₀ : lowerCut (flipOuter f) < σ (upperTrace f z) :=
    show (lowerCut (flipOuter f):ℝ) < 1-(upperTrace f z:ℝ) by linarith only [hr]
  obtain ⟨v,hv⟩ := iInf_lt_iff.mp h₀
  obtain ⟨hv',hv''⟩ := iInf_lt_iff.mp hv
  have he := zero_from_traces hf ha h
  rw [Measure.volume_eq_prod] at he
  obtain ⟨δ,hδ,hd⟩ := low_hit hv' (Measure.ae_ae_of_ae_prod he)
  obtain ⟨y,hy,hy',hk⟩ := regular_between hb hz z.2.2 hd
  refine ⟨δ,y,hδ.1,hy,hy',hk ?_⟩
  have hl : (upperTrace (flipOuter f) δ:ℝ) < 1-(upperTrace f z:ℝ) :=
    (upperTrace_mono (flipOuter_alt ha) hδ.2.le).trans_lt hv''
  have hg : (upperTrace f y:ℝ) ≤ upperTrace f z := upperTrace_mono ha hy'.le
  change (upperTrace f y:ℝ) + upperTrace (flipOuter f) δ < 1
  linarith only [hl,hg]

lemma column_floor (hf : Measurable f) (ha : Alternating f)
    {i x δ : I} (hi : i < x)
    (ht : threshold f (δ,i) = 0)
    (ho : IncomingTest 1 f (i,x))
    (hz : (inDeg f (i,x):ℝ) = 1 → (outDeg f (i,x):ℝ) = 0)
    (hd : (outDeg f (i,x):ℝ) ≠ 0) :
    (δ:ℝ) ≤ outDeg f (i,x) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hi
  have hl (z : I) (hw : 0 < z) : (δ:ℝ) ≤ 1-Tree.incoming (event f) (z,i) := by
    have hn : f (δ,z,i) ≠ true := fun e => (threshold_pos ha hw e).ne' ht
    exact le_sub_comm.mp (value_upper ha hn)
  have he := incoming_floor hf ha hq hq' ho hl (R:=0) le_rfl (Or.inl rfl)
  have hp : (inDeg f (i,x):ℝ) < 1 := lt_of_le_of_ne (inDeg f _).2.2 (fun e => hd (hz e))
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hp)
  change ((δ:ℝ)+0)*(1-(inDeg f (i,x):ℝ))-(q:ℝ)*0 ≤
    (1-(inDeg f (i,x):ℝ))*(outDeg f (i,x):ℝ) at he
  linarith only [he]

lemma gap_incoming (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {b : ℝ} (hb : 0 ≤ b) {y δ : I} (hy : b < (y:ℝ)) (ht : threshold f (δ,y) = 0) :
    ∀ᵐ x, y < x → inverseTrace f x = b → ∀ i : I, σ δ < i → 1-b ≤ (inDeg f (x,i):ℝ) := by
  have ho : Optimal (2-2*1) f := by
    rw [mul_one,sub_self]
    exact fun _ hg => h.1 _ hg.nullMeasurable
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae ((incoming_of_ordered hf ho).and (full_implies_zero hf h))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  intro hyx hx' i hi
  let c : I := ⟨b,hb,hy.le.trans y.2.2⟩
  have sub : Ioi c ⊆ {z | f (z,x,i) = true} := by
    intro z hz
    obtain ⟨w,hw,hv,hh⟩ := regular_between hb
      (lt_min hy (show b < (z:ℝ) from hz)) (le_trans (min_le_left _ _) y.2.2) hx
    obtain ⟨hw',hw''⟩ := lt_min_iff.mp hv
    have hm : threshold f (δ,w) = 0 := le_antisymm
      ((threshold_mono ha (show (δ,w) ≤ (δ,y) from ⟨le_rfl,hw'.le⟩)).trans_eq ht)
      (threshold f _).2.1
    have hd : (outDeg f (w,x):ℝ) ≠ 0 := fun e =>
      hw.not_ge ((le_inverseTrace ha (le_of_outDeg_zero ha e)).trans_eq hx')
    have hl := column_floor hf ha ((show w < y from hw').trans hyx) hm hh.1 hh.2.1 hd
    apply Bool.le_iff_imp.mp (ha (show w ≤ z from hw''.le) le_rfl le_rfl)
    by_contra hn
    have hu : (outDeg f (w,x):ℝ) ≤ 1-(i:ℝ) :=
      value_upper (flipOuter_alt ha) (i:=x) (x:=w) (z:=i) hn
    linarith only [hl,hu,show 1-(δ:ℝ) < i from hi]
  have e := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Ioi c),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr c.2.2)] at e
  exact e

#print axioms gap_incoming
end Colouring.Continuum
