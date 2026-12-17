module

public import MiddleSplit
public import SharpProjectionTail

@[expose] public section


/-! A positive upper plateau cannot have a rank strictly inside
the core at which both of the opposite tail widths vanish. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau
variable {f : Rule}

lemma cuts_overlap (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0) :
    1 ≤ upperCut f + upperCut (flipOuter f) := by
  have he := plateau_sign h.meas h.alt h.min (upperCut_lt h.alt hn)
    (upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos hn))
  have hi := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
    (volume.ae_ne (1:I))
  have hj := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
    (volume.ae_ne (1:I))
  obtain ⟨p,hp,e,hi,hj⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (ae_restrict_of_ae (he.and (hi.and hj)))
  exact (e.mp hp).trans (add_le_add (le_upper_cut (lt_of_le_of_ne p.1.2.2 hi))
    (le_upper_cut (lt_of_le_of_ne p.2.2.2 hj)))

lemma cost_pos (h : Selected f) (hc : q f < upperCut f) :
    0 < mean (flipTies f)-mean f := by
  have i₁ := int_mul (mA f) (ma h.alt) (A_box f) (a_box f)
  have hn : 0 ≤ (fun i => A f i*a f i) :=
    fun i => mul_nonneg (A_box f i).1 (a_box f i).1
  rw [flip_cost h]
  refine add_pos_of_pos_of_nonneg (lt_of_le_of_ne (integral_nonneg hn) ?_)
    (integral_nonneg fun i => mul_nonneg (B_box f i).1 (b_box f i).1)
  intro he
  obtain ⟨x,hx,hx',hi⟩ := regular_between (qpos h).le hc (upperCut_box f).2
    ((integral_eq_zero_iff_of_nonneg hn i₁).mp he.symm)
  obtain ⟨z,hz⟩ := iInf_lt_iff.mp (show lowerCut f < x from hx)
  obtain ⟨hz',he'⟩ := iInf_lt_iff.mp hz
  have ht : 0 < A f x := lt_of_lt_of_le (show (0:ℝ) < z from hz') (le_inverseTrace h.alt he'.le)
  have ha : 0 < a f x := sub_pos.mpr (upper_before_cut h.alt hx')
  exact (mul_pos ht ha).ne hi.symm

theorem split_positive (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    {c : I} (hc : c ∈ core f) : 0 < a f c ∨ 0 < b f c := by
  by_contra! h'
  have ea := le_antisymm h'.1 (a_box f c).1
  have eb := le_antisymm h'.2 (b_box f c).1
  have h₁ : upperCut f ≤ (c:ℝ) := le_of_not_gt fun hh =>
    (sub_pos.mpr (show (upperTrace f c:ℝ) < 1 from upper_before_cut h.alt hh)).ne ea.symm
  have h₂ : upperCut (flipOuter f) ≤ 1 - (c:ℝ) := le_of_not_gt fun hh =>
    (sub_pos.mpr (show (upperTrace (flipOuter f) (σ c):ℝ) < 1 from
      upper_before_cut (flipOuter_alt h.alt) (x:=σ c) hh)).ne eb.symm
  have hx : q f < upperCut f := lt_of_lt_of_le (show q f < (c:ℝ) from hc.1)
    (by linarith only [cuts_overlap h hn,h₂])
  have hz : mean (flipTies f)-2*agreement volume f = 0 := by
    rw [top_law h.meas h.alt h.min]
    apply integral_eq_zero_of_ae
    filter_upwards with i
    change a f i*b f i = 0
    rcases le_total c i with k|k
    · have h₃ : a f i ≤ a f c := tailWidth_anti h.alt k
      rw [le_antisymm (h₃.trans_eq ea) (a_box f i).1,zero_mul]
    · have h₃ : b f i ≤ b f c := tailWidth_anti (flipOuter_alt h.alt)
        (unitInterval.symm_le_symm.mpr k)
      rw [le_antisymm (h₃.trans_eq eb) (b_box f i).1,mul_zero]
  have hh := (qt h).2.2.2.2.2
  unfold H at hh
  linarith only [hh,hz,cost_pos h hx]

#print axioms split_positive
end Colouring.Continuum.ZPlateau
