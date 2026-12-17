module

public import SharpProjectionSign

@[expose] public section


/-! P04. Both projection lengths are kept separate. The trace
length upperCut may be smaller than the first plateau rank plateauCut. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma high_hit {x : I} (hx : x < 1) {P : I → Prop} (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x (1:I), P i := by
  have e : volume (Ioo x (1:I)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae e (ae_restrict_of_ae hp)

theorem inv_projection (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hL : upperCut f < 1) (hM : upperCut (flipOuter f) < 1) :
    ∀ᵐ x, (noPlateau f x → inverseTrace f x ≤ 1 - upperCut (flipOuter f)) ∧
      (¬noPlateau f x → 1 - upperCut (flipOuter f) ≤ inverseTrace f x) := by
  have hs := plateau_sign hf ha h hL hM
  rw [Measure.volume_eq_prod] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
  constructor
  · intro hn
    by_contra! h'
    obtain ⟨v,hv,hv'⟩ := exists_between (sub_lt_comm.mp h')
    let z : I := ⟨v,(sub_nonneg.mpr (show inverseTrace f x ≤ 1 from measureReal_le_one)).trans hv.le,
      hv'.le.trans hM.le⟩
    have hu := upper_before_cut (flipOuter_alt ha) (x:=z) hv'
    obtain ⟨y,hy,he⟩ := high_hit hu hx
    have hw : v ≤ inverseTrace (flipOuter f) y :=
      le_inverseTrace (flipOuter_alt ha) hy.1.le
    exact (hn y hy.2).ne (he.mpr (by linarith only [hv,hw]))
  · intro hn
    unfold noPlateau at hn
    push Not at hn
    obtain ⟨z,hz,he⟩ := hn
    obtain ⟨y,hy,hv⟩ := high_hit hz hx
    have hw : threshold f (x,y) = 1 := le_antisymm (threshold f (x,y)).2.2
      (he.trans (threshold_mono ha (show (x,z) ≤ (x,y) from ⟨le_rfl,hy.1.le⟩)))
    have hh := hv.mp hw
    have hu := le_upper_cut (f:=flipOuter f) hy.2
    linarith only [hh,hu]

lemma high_in_bound (ha : Alternating f) {x i y z : I}
    (hi : i < 1) (hr : upperTrace f x = 1)
    (hp : ∀ᵐ l : I, f (x,i,l) = true ↔ (inDeg f (x,i):ℝ) + outDeg f (i,l) < 1)
    (hy : y < 1) (hz : z ≤ i) (hme : threshold f (z,y) = 1) :
    (inDeg f (x,i):ℝ) < y := by
  have h₀ : volume {l | f (x,i,l) = true} ≠ 0 := by
    intro he
    have h₁ : (outDeg f (x,i):ℝ) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he
    exact hi.not_ge (hr.symm.trans_le (le_of_outDeg_zero ha h₁))
  obtain ⟨l,hl,hp',hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀
    (ae_restrict_of_ae (hp.and (volume.ae_ne (1:I))))
  have hu : threshold f (i,y) = 1 := le_antisymm (threshold f (i,y)).2.2
    (hme.symm.trans_le (threshold_mono ha (show (z,y) ≤ (i,y) from ⟨hz,le_rfl⟩)))
  have hb : f (i,l,y) = true := bit_of_lt ha ((lt_of_le_of_ne (show l ≤ (1:I) from l.2.2) hn).trans_eq hu.symm)
  linarith only [outDeg_lower ha hy hb,hp'.mp hl]

theorem inv_projection_outer (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x, upperTrace f x = 1 → 1 - plateauCut (flipOuter f) ≤ inverseTrace f x := by
  have he := after_response h hf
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

#print axioms inv_projection
#print axioms inv_projection_outer
end Colouring.Continuum
