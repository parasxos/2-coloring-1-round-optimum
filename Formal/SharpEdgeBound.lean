module

public import SharpEdgeLimit

@[expose] public section


/-! P06 and P07. The two endpoint comparisons needed for the
edge argument do not require a mean selection or an interior tie
test. They can be used after the reversed complement. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

lemma weak_top_sign (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) :
    ∀ᵐ p : I × I, (threshold f p = 1 → 1 ≤ inverseTrace f p.1 + inverseTrace (flipOuter f) p.2)
      ∧ (1 < inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 → threshold f p = 1) := by
  have he := ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
    (Action.col_eq hf ha))
  have hg := ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
    (Action.col_eq (flipOuter_meas hf) (flipOuter_alt ha)))
  filter_upwards [Action.high_payoff hf ha hr,he,hg] with p hp hx hy
  have hz : Action.row (Action.hiL f) p.2 = 1-inverseTrace (flipOuter f) p.2 := hy
  rw [hx,hz,Action.one] at hp
  by_cases h : p ∈ Action.hiC f
  · rw [indicator_of_mem h,Pi.one_apply] at hp
    exact ⟨fun _ => by linarith only [hp,le_max_right (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - (1-1)) 0],fun _ => h⟩
  rw [indicator_of_notMem h,zero_mul] at hp
  exact ⟨fun e => (h e).elim,fun e => by exfalso; linarith only [hp,e,le_max_left (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - (1-1)) 0]⟩

lemma weak_edges (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) :
    ∀ᵐ x : I, ((x:ℝ) < upperCut f → inverseTrace f x ≤ bCut f) ∧
      (plateauCut f < (x:ℝ) → bCut f ≤ inverseTrace f x) := by
  have hs := weak_top_sign hf ha hr
  rw [Measure.volume_eq_prod] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
  constructor
  · intro hn
    by_contra! h'
    obtain ⟨v,hv,hv'⟩ := exists_between (sub_lt_comm.mp h')
    let z : I := ⟨v,(sub_nonneg.mpr (show inverseTrace f x ≤ 1 from measureReal_le_one)).trans hv.le,
      hv'.le.trans (upperCut_box _).2⟩
    have hu := upper_before_cut (flipOuter_alt ha) (x:=z) hv'
    obtain ⟨y,hy,he⟩ := high_hit hu hx
    have hw : v ≤ inverseTrace (flipOuter f) y :=
      le_inverseTrace (flipOuter_alt ha) hy.1.le
    have hh : threshold f (x,y) = 1 := he.2 (by linarith only [hv,hw])
    exact (upper_before_cut ha hn).not_ge (hh.symm.trans_le (threshold_le_upperTrace f x hy.2))
  · intro hn
    obtain ⟨z,hz,he⟩ := plateau_after_cut ha hn
    obtain ⟨y,hy,hv⟩ := high_hit hz hx
    have hw : threshold f (x,y) = 1 := le_antisymm (threshold f (x,y)).2.2
      (he.symm.trans_le (threshold_mono ha (show (x,z) ≤ (x,y) from ⟨le_rfl,hy.1.le⟩)))
    have hh := hv.1 hw
    have hu := le_upper_cut (f:=flipOuter f) hy.2
    unfold bCut
    linarith only [hh,hu]

lemma basic_cost (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p, f p = true ↔ incident f p < 1) {d : ℝ} (hd : bCut f ≤ d) (hu : d ≤ upperCut f) :
    edgeCost f d ≤ aCut f*(upperCut f-d) := by
  let l : I := ⟨upperCut f,upperCut_box _⟩
  let g := (Ici l).indicator (fun _ => upperCut f - d)
  have he : edgeCost f d ≤ ∫ z, g z := by
    refine integral_mono_ae (edgeCost_int _ _) ((integrable_const _).indicator measurableSet_Ici) ?_
    filter_upwards [weak_edges hf ha hr,volume.ae_ne (1:I)] with z hz hn
    unfold g
    by_cases h : l ≤ z
    · rw [indicator_of_mem (show z ∈ Ici l from h)]
      exact max_le (sub_le_sub (le_upper_cut (lt_of_le_of_ne z.2.2 hn)) le_rfl) (sub_nonneg.mpr hu)
    rw [indicator_of_notMem (show z ∉ Ici l from h)]
    exact max_le (sub_nonpos.mpr ((hz.1 (lt_of_not_ge h)).trans hd)) le_rfl
  unfold g at he
  rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,measureReal_def,
    unitInterval.volume_Ici,ENNReal.toReal_ofReal (sub_nonneg.mpr l.2.2)] at he
  exact he

theorem basic_edge (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p, f p = true ↔ incident f p < 1)
    (ho : Optimal 0 (flipOuter f))
    (hm : plateauCut (flipOuter f) = upperCut (flipOuter f)) {C : ℝ}
    (hC : shortArea (flipOuter f) (lowerCut (flipOuter f)) = t f*(1-t f) - C)
    (hu : t f < aCut f) :
    ∀ j : I, upperCut (flipOuter f) < (j:ℝ) →
      aCut f+t f-C/(aCut f-t f) ≤ inverseTrace (flipOuter f) j := by
  intro j hj
  obtain ⟨i,hi,hi',he,hh⟩ := regular_between (upperCut_box _).1 hj j.2.2
    ((edge_limit hf ha ho (lowerCut (flipOuter f))).and
      (weak_edges (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_response hr)))
  have ht : aCut f ≤ inverseTrace (flipOuter f) i := hh.2 (hm.trans_lt hi)
  have hl : bCut f ≤ 1-inverseTrace (flipOuter f) i :=
    sub_le_sub_left (le_upper_cut (hi'.trans_le j.2.2)) _
  have hn : 1-inverseTrace (flipOuter f) i ≤ upperCut f := sub_le_comm.mp ht
  have hp := he.trans (basic_cost hf ha hr hl hn)
  rw [hC] at hp
  refine le_trans ?_ (inverseTrace_mono _ hi'.le)
  rw [sub_le_comm,le_div_iff₀ (sub_pos.mpr hu)]
  change t f*(1-t f)-C - t f*(1-inverseTrace (flipOuter f) i) ≤
    aCut f*(upperCut f-(1-inverseTrace (flipOuter f) i)) at hp
  unfold aCut at hp ⊢
  linarith only [hp]

#print axioms basic_edge
end Colouring.Continuum
