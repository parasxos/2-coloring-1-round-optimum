module

public import LimitShell

@[expose] public section


open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

private lemma ind_imp {X Y : Type} {s : Set X} {t : Set Y} {x : X} {y : Y}
    (h : x ∈ s → y ∈ t) : ind s x ≤ ind t y := by
  by_cases hx : x ∈ s
  · simp [ind,hx,h hx]
  · simpa [ind,hx] using (ind_bounds t y).1

theorem full_lines {f : Rule} (hf : Measurable f) (ha : Alternating f)
    {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)
    (hm : ∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ))
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f))) :
    volume.real (fullRows f) < τ ∧ volume.real (fullCols f) < τ ∧
      1 < volume.real (fullRows f) + volume.real (fullCols f) := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 from zero_lt_one)
  choose t hp hvu he using fun n => positive_near_zero hf ht hm hc (hv n).1 (hv n).2
  have ht' : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv' (fun n => (hp n).le) hvu
  have hB : (∫ x, ∫ y, B f x y) < 1 := by
    have hh := bottom_hole hf ha ht hu hm hc
    have hpos : 0 < volume.real {p | threshold f p = 0} :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by have := sub_pos.mpr hu; positivity) hh) ht.le
    have hi : Integrable ((centerLow f).indicator (1 : I × I → ℝ)) volume :=
      (integrable_const _).indicator (centerLow_meas hf)
    have h := integral_prod _ (show Integrable _ ((volume : Measure I).prod volume) from hi)
    change (∫ x, ∫ y, (centerLow f).indicator (1 : I × I → ℝ) (x,y)) < 1
    rw [← h,integral_indicator_one (centerLow_meas hf)]
    exact (center_mass hf).trans_lt (by linarith)
  have hl := rows_meas hf ha
  have hr := cols_meas hf ha
  have hv := Sharp.limiting_chord (μ := (volume : Measure I))
    (A := L f) (B := B f) (C := R f) (U := ind (fullRows f)) (V := ind (fullCols f))
    (measurable_const.indicator (leftLow_meas hf ha))
    (measurable_const.indicator (centerLow_meas hf))
    (measurable_const.indicator (rightLow_meas hf ha))
    (measurable_const.indicator hl) (measurable_const.indicator hr)
    (fun x y => ind_bounds _ _) (fun x y => ind_bounds _ _) (fun x y => ind_bounds _ _)
    (ind_bounds _) (ind_bounds _)
    (fun x y => ind_imp (fun e z hz => threshold_pos ha e.1 (e.2 z hz)))
    (fun x y => ind_imp (fun e z hz => threshold_pos ha e.1 (e.2 z hz)))
    (fun x y => ind_imp (fun e => by
      rcases eq_or_lt_of_le (show (0:I) ≤ x from x.2.1) with h|h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (e x h))))
    (fun x y => ind_imp (fun e => by
      rcases eq_or_lt_of_le (show (0:I) ≤ x from x.2.1) with h|h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (e x h))))
    ht hu hB (limit_cost hf ha hp ht' he)
  unfold ind at hv
  rwa [integral_indicator_one hl,integral_indicator_one hr] at hv
end Colouring.Continuum
#print axioms Colouring.Continuum.full_lines
