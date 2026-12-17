module

public import SharpProjectionTrial

@[expose] public section


/-! P06. The final ordered trial can be applied at ordinary
labels. A lower bound for its gain is uniform in the second label,
so the only convergence needed is the integrated high price. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule}

lemma positive_inverse (ha : Alternating f) {i : I} (hi : lowerCut f < i) :
    0 < inverseTrace f i := by
  obtain ⟨x,hx⟩ := iInf_lt_iff.mp hi
  obtain ⟨hx',he⟩ := iInf_lt_iff.mp hx
  exact lt_of_lt_of_le (show (0:ℝ) < x from hx') (le_inverseTrace ha he.le)

lemma plateau_out_bound (ha : Alternating f) {i j y : I}
    (hy : y < 1) (ht : threshold f (y,i) = 1)
    (hj : i < upperTrace (flipOuter f) j)
    (hr : ∀ᵐ l, f (l,i,j) = true ↔ (inDeg f (l,i):ℝ) + outDeg f (i,j) < 1) :
    (outDeg f (i,j):ℝ) < y := by
  have he : volume {l | f (l,i,j) = true} ≠ 0 := fun h =>
    above_upper_bit (flipOuter_alt ha) hj ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  obtain ⟨l,hl,hp,hl'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he
    (ae_restrict_of_ae (hr.and (volume.ae_ne (1:I))))
  have hu : l < 1 := lt_of_le_of_ne l.2.2 hl'
  have hb : f (y,l,i) = true := bit_of_lt ha (hu.trans_eq ht.symm)
  linarith only [inDeg_lower ha hy hb,hp.mp hl]

lemma midpoint_probe (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hL : 0 < upperCut f)
    (hM : plateauCut f < 1-(lowerCut (flipOuter f):ℝ))
    (h₁ : ∀ i : I, i < 1 → inverseTrace (flipOuter f) i < upperCut (flipOuter f))
    (h₂ : ∀ v : I, 1-upperCut f < (v:ℝ) →
      upperCut (flipOuter f) < (upperTrace (flipOuter f) v:ℝ)) :
    False := by
  let g := flipOuter f
  let M : I := ⟨upperCut g,upperCut_box _⟩
  let a := 1-upperCut f
  have h₀ : 0 ≤ a := sub_nonneg.mpr (upperCut_box _).2
  obtain ⟨y,hy,hy',_⟩ := regular_between (plateauCut_box f).1 hM
    (sub_le_self _ (lowerCut _).2.1) (show ∀ᵐ _ : I, True from Eventually.of_forall fun _ => trivial)
  have hy₀ : y < 1 := hy'.trans_le (sub_le_self _ (lowerCut _).2.1)
  obtain ⟨z,hz,hz'⟩ := plateau_after_cut ha hy
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (show lowerCut g < σ y from
    show (lowerCut g:ℝ) < 1-(y:ℝ) by exact lt_sub_comm.mp hy')
  let B := inverseTrace g ξ
  have hB : 0 < B := positive_inverse (flipOuter_alt ha) hξ
  let ε := B*(1-(ξ:ℝ)-y)/2
  have hε : 0 < ε := half_pos (mul_pos hB (sub_pos.mpr (lt_sub_comm.mp
    (show (ξ:ℝ) < 1-(y:ℝ) from hξ'))))
  obtain ⟨v,hv,hv',_⟩ := regular_between h₀ (lt_min (lt_add_of_pos_right _ hε)
    (show a < 1 by unfold a; linarith only [hL])) (min_le_right _ _)
    (show ∀ᵐ _ : I, True from Eventually.of_forall fun _ => trivial)
  obtain ⟨hva,hv₁⟩ := lt_min_iff.mp hv'
  obtain ⟨w,hw⟩ := lt_iSup_iff.mp (show M < upperTrace g v from h₂ v hv)
  obtain ⟨hw',hw''⟩ := lt_iSup_iff.mp hw
  have ho : Optimal (2-2*1) g := by
    rw [mul_one,sub_self]
    exact fun _ hg => (flipOuter_minimal hf h).1 _ hg.nullMeasurable
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have hm := mp.quasiMeasurePreserving.ae (incoming_of_ordered (flipOuter_meas hf) ho)
  have hr := prior_response h hf
  rw [Measure.volume_eq_prod] at hm hr
  obtain ⟨t,hp,ht,hu⟩ := Action.sample_high
    ((Measure.ae_ae_of_ae_prod hm).and (Measure.ae_ae_of_ae_prod hr))
  let C := (1-∫ z, inverseTrace f z)
  have hh : ∀ᶠ n in atTop, C-ε < TopAxis.charge f (t n) :=
    (TopAxis.lim_charge hf ha hp ht).eventually (lt_mem_nhds (sub_lt_self C hε))
  obtain ⟨n,hc,hn⟩ := (hh.and (ht.eventually (lt_mem_nhds (max_lt hz hw')))).exists
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  obtain ⟨j,hj,hj',ho',hr'⟩ := regular_between
    (show 0 ≤ inverseTrace g (t n) from measureReal_nonneg)
    (h₁ _ (hp n)) (upperCut_box _).2 ((hu n).1.and (hu n).2)
  have hi : t n < upperTrace g j :=
    lt_of_not_ge (fun e => hj.not_ge (le_inverseTrace (flipOuter_alt ha) e))
  have hz₁ : threshold f (y,t n) = 1 := le_antisymm (threshold f _).2.2
    (hz'.symm.trans_le (threshold_mono ha (show (y,z) ≤ (y,t n) from ⟨le_rfl,hn₁.le⟩)))
  have he := plateau_out_bound ha hy₀ hz₁ hi hr'
  have hw₁ : threshold f (w,v) > M := hw''
  have hy₁ : f (t n,j,v) = true :=
    bit_of_lt ha (((show j < M from hj').trans hw₁).trans_le
      (threshold_mono ha (show (w,v) ≤ (t n,v) from ⟨hn₂.le,le_rfl⟩)))
  let D := (outDeg f (t n,j):ℝ)
  have hD : 1-(v:ℝ) ≤ D := outDeg_lower ha hv₁ hy₁
  have hm' : max (upperCut f-D) 0 < ε := max_lt
    (by unfold a at hva; linarith only [hva,hD]) hε
  have htrial := projection_trial hf ha (hp n) (show j < 1 from
    hj'.trans_le (upperCut_box _).2) (ξ:=ξ) ho'
  change B*(1-(ξ:ℝ)-D) ≤ max (upperCut f-D) 0 + C - TopAxis.charge f (t n) at htrial
  have hlow : 2*ε ≤ B*(1-(ξ:ℝ)-D) := by
    unfold ε
    have hu : D < y := he
    linarith only [mul_le_mul_of_nonneg_left hu.le hB.le]
  linarith only [hlow,hm',hc,htrial]

theorem projection_closed (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : (lowerCut (flipOuter f):ℝ) < 1-plateauCut f)
    {z : I} (hz : 1-upperCut (flipOuter f) < (z:ℝ)) (hz' : z ≤ lowerCut f)
    (hv : (upperTrace f z:ℝ) + lowerCut (flipOuter f) < 1) :
    upperCut f = plateauCut f ∧ upperCut (flipOuter f) = plateauCut (flipOuter f) := by
  have hm := no_projection_gap (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h) hu
  refine ⟨le_antisymm (upper_le_plateau f) (le_of_not_gt fun h' => ?_),hm⟩
  obtain ⟨h₁,h₂⟩ := gap_sides hf ha h hn h' hm hz hz' hv
  have hl := lt_of_le_of_lt (sub_nonneg.mpr (upperCut_box _).2) hz
  exact midpoint_probe hf ha h (hl.trans_le (le_trans (show (z:ℝ) ≤ lowerCut f from hz')
    (upper_cut_ge hf ha h))) (lt_sub_comm.mp hu) h₁ h₂

#print axioms projection_closed
end Colouring.Continuum
