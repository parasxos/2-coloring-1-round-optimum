module

public import SharpProjectionBand

@[expose] public section


/-! No gap on the far side uses only the strict response. This
form may therefore be applied to a dual optimizer whose mean
need not be minimal. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma strict_after (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) :
    ∀ᵐ p : I × I, ∀ᵐ l : I, f (p.1,p.2,l) = true ↔
      (inDeg f p:ℝ) + outDeg f (p.2,l) < 1 := by
  have w : MeasurePreserving (fun x : (I × I) × I => (x.1.1,x.1.2,x.2)) volume volume :=
    volume_preserving_prodAssoc
  have a := w.quasiMeasurePreserving.ae hr
  rw [Measure.volume_eq_prod] at a
  exact Measure.ae_ae_of_ae_prod a

theorem strict_plateau_inverse (hf : Measurable f) (ha : Alternating f) (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) :
    ∀ᵐ x, noPlateau f x → inverseTrace f x = lowerTrace f x := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae ((strict_after hr).and (out_positive_lt hr))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,inverseD_ae ha] with x hx h'
  intro hn
  rw [← h',← inBand_one ha]
  apply measureReal_congr
  filter_upwards [hx] with y hy
  refine ⟨fun hd => ?_,fun h₀ => Classical.byContradiction fun h₁ => (hy.2 h₁).ne h₀⟩
  have h₀ : ∀ᵐ z : I, f (y,x,z) = false := mass_zero_ae hd
  obtain ⟨t,hp,ht,hr⟩ := Action.sample_high (hy.1.and h₀)
  have he : ∀ n, 1 ≤ (inDeg f (y,x):ℝ)+outDeg f (x,t n) := by
    intro n
    exact le_of_not_gt (fun e => Bool.false_ne_true ((hr n).2.symm.trans ((hr n).1.mpr e)))
  have ht' := tendsto_const_nhds (x:=(inDeg f (y,x):ℝ)) |>.add (noPlateau_limit hf ha hp ht hn)
  have h₁ := ge_of_tendsto ht' (Eventually.of_forall he)
  exact le_antisymm (inDeg f (y,x)).2.2 (by simpa using h₁)

theorem strict_inv_projection_outer (hf : Measurable f) (ha : Alternating f) (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) :
    ∀ᵐ x, upperTrace f x = 1 → 1 - plateauCut (flipOuter f) ≤ inverseTrace f x := by
  have he := strict_after hr
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,in_high_limit hf ha] with x hx hh
  intro hr
  by_contra! h'
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_sub_comm.mp h')
  let y : I := ⟨v,(plateauCut_box _).1.trans hv.le,
    hv'.le.trans (sub_le_self _ (show 0 ≤ inverseTrace f x from measureReal_nonneg))⟩
  have hy : y < 1 :=
    hv'.trans_le (sub_le_self _ (show 0 ≤ inverseTrace f x from measureReal_nonneg))
  obtain ⟨z,hz,hm⟩ := plateau_after_cut (flipOuter_alt ha) (x:=y) hv
  obtain ⟨t,hp,ht,hu⟩ := Action.sample_high hx
  have hs : 1 - inverseTrace f x ≤ v := by
    apply le_of_tendsto (hh t hp ht)
    filter_upwards [ht.eventually (lt_mem_nhds hz)] with n hn
    exact (high_in_bound ha (hp n) hr (hu n) hy hn.le hm).le
  exact hv'.not_ge hs

theorem strict_no_projection_gap (hf : Measurable f) (ha : Alternating f) (hr : ∀ᵐ p, f p = true ↔ incident f p < 1)
    (hu : (lowerCut f:ℝ) < 1 - plateauCut (flipOuter f)) :
    upperCut f = plateauCut f := by
  refine le_antisymm (upper_le_plateau f) (le_of_not_gt fun h' => ?_)
  obtain ⟨x,hx,hx',hi,hj⟩ := regular_between (upperCut_box f).1 h' (plateauCut_box f).2
    ((strict_plateau_inverse hf ha hr).and (strict_inv_projection_outer hf ha hr))
  have hl := hj (upper_after_cut ha hx)
  rw [hi (plateau_before_cut ha hx')] at hl
  have hm : (lowerTrace f x:ℝ) ≤ lowerCut f :=
    lower_le_cut (hx'.trans_le (plateauCut_box f).2)
  exact hu.not_ge (hl.trans hm)

#print axioms strict_no_projection_gap
end Colouring.Continuum
