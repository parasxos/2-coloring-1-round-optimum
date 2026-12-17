module

public import SharpEdgeWidth

@[expose] public section


/-! P07 and P08. Use the actual value of the generalized inverse
at M, equal to its limit from above. Its lower bounds hold through
all jumps because inverseTrace uses closed sublevel sets. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

def edgeInv (f : Rule) : I := ⟨inverseTrace (flipOuter f) (upperRank (flipOuter f)),
  measureReal_nonneg,measureReal_le_one⟩

lemma right_closed (ha : Alternating f) {x : I} (hx : x < 1)
    {c : ℝ} (hb : ∀ᵐ y : I, x < y → c ≤ inverseTrace f y) :
    c ≤ inverseTrace f x := by
  obtain ⟨z,hz,hz'⟩ := high_hit hx hb
  have hc' : c ≤ 1 := (hz' hz.1).trans measureReal_le_one
  by_contra! h'
  obtain ⟨v,hv,hv'⟩ := exists_between h'
  let w : I := ⟨v,le_trans measureReal_nonneg hv.le,hv'.le.trans hc'⟩
  have h₀ : x < upperTrace f w :=
    lt_of_not_ge (fun e => hv.not_ge (le_inverseTrace ha e))
  obtain ⟨y,hy,hy',hk⟩ := regular_between x.2.1 (show (x:ℝ) < upperTrace f w from h₀)
    (upperTrace f w).2.2 hb
  exact hy'.not_ge (le_of_lt_inverseTrace ha (z:=w) (hv'.trans_le (hk hy)))

lemma edge_lower_bound (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    1 - q f + t f/2 < (edgeInv f:ℝ) := by
  let c := aCut f+t f-area (flipOuter f)/(aCut f-t f)
  have hc : 1 - q f + t f/2 < c := by
    unfold c
    rw [lt_sub_comm,div_lt_iff₀ (sub_pos.mpr hu)]
    have he := projection_small h hn hu hv
    unfold aCut at he ⊢
    linarith only [he]
  have ho : Optimal 0 (flipOuter f) :=
    fun _ hg => (flipOuter_minimal h.meas h.min).1 _ hg.nullMeasurable
  have hb := basic_edge h.meas h.alt h.response ho (projection_endpoints h hn hu hv).2.symm
    (shortArea_cut (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min)) hu
  exact hc.trans_le (right_closed (flipOuter_alt h.alt)
    (x:=upperRank (flipOuter f)) (upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos hn))
    (Eventually.of_forall hb))

lemma edge_range (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    bCut f ≤ (σ (edgeInv f):ℝ) ∧ (σ (edgeInv f):ℝ) < q f-t f/2 := by
  have hr : upperRank (flipOuter f) < 1 := upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos hn)
  refine ⟨sub_le_sub_left (le_upper_cut hr) _,?_⟩
  change 1-(edgeInv f:ℝ) < _
  linarith only [edge_lower_bound h hn hu hv]

lemma edge_band (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) {x : I}
    (hx : lowerCut (flipOuter f) < x) (hx' : x < edgeInv f) :
    (upperTrace (flipOuter f) x:ℝ) = upperCut (flipOuter f) := by
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  have hl := trace_lower_plateau hf ha hm hx
  rw [← (projection_endpoints h hn hu hv).2] at hl
  exact le_antisymm (le_of_lt_inverseTrace ha (x:=upperRank (flipOuter f)) (z:=x) hx') hl

lemma sharp_cost (h : Selected f) (hu : t f < aCut f)
    {d : ℝ} (hd : bCut f ≤ d) (hd' : d ≤ q f) :
    edgeCost f d ≤ aCut f*(upperCut f-d) - (upperCut f-q f)*(aCut f-t f) := by
  let l := upperRank f
  let g := (Ici l).indicator (fun _ => upperCut f - d)
  let k := (Ioo l (edge f)).indicator (fun _ => upperCut f - q f)
  have ig : Integrable g volume := (integrable_const _).indicator measurableSet_Ici
  have ik : Integrable k volume := (integrable_const _).indicator measurableSet_Ioo
  have hl : lowerCut f ≤ l := upper_cut_ge h.meas h.alt h.min
  have he : l < edge f := show upperCut f < 1-t f from lt_sub_comm.mp hu
  have he' : d ≤ upperCut f := hd'.trans hl
  have hb : edgeCost f d ≤ ∫ z, g z-k z := by
    refine integral_mono_ae (edgeCost_int _ _) (ig.sub ik) ?_
    filter_upwards [weak_edges h.meas h.alt h.response,volume.ae_ne (1:I)] with z hz hn
    unfold g k
    by_cases h₀ : z ∈ Ioo l (edge f)
    · rw [indicator_of_mem h₀,indicator_of_mem (show z ∈ Ici l from h₀.1.le)]
      have hc : A f z ≤ q f := (core_bounds h ⟨hl.trans_lt h₀.1,h₀.2⟩).1
      unfold A at hc
      exact max_le (by linarith only [hc]) (by linarith only [hd'])
    rw [indicator_of_notMem h₀,sub_zero]
    by_cases h₁ : l ≤ z
    · rw [indicator_of_mem (show z ∈ Ici l from h₁)]
      exact max_le (sub_le_sub (le_upper_cut (lt_of_le_of_ne z.2.2 hn)) le_rfl) (sub_nonneg.mpr he')
    rw [indicator_of_notMem (show z ∉ Ici l from h₁)]
    exact max_le (sub_nonpos.mpr ((hz.1 (lt_of_not_ge h₁)).trans hd)) le_rfl
  rw [integral_sub ig ik] at hb
  unfold g k at hb
  rw [integral_indicator measurableSet_Ici,integral_indicator measurableSet_Ioo,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,massIoo he.le,measureReal_def,
    unitInterval.volume_Ici,ENNReal.toReal_ofReal (sub_nonneg.mpr l.2.2)] at hb
  change edgeCost f d ≤ (1-upperCut f)*(upperCut f-d) -
    (1-t f-upperCut f)*(upperCut f-q f) at hb
  unfold aCut
  linarith only [hb]

theorem sharp_edge (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    (σ (edgeInv f):ℝ) ≤ q f-t f+area (flipOuter f)/(aCut f-t f) := by
  let g := flipOuter f
  have hm := flipOuter_minimal h.meas h.min
  have ho : Optimal 0 (flipOuter f) := fun _ hg => hm.1 _ hg.nullMeasurable
  have hr : upperRank g < 1 := upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos hn)
  have he : 1-q f+t f-area g/(aCut f-t f) ≤ (edgeInv f:ℝ) := by
    refine right_closed (flipOuter_alt h.alt) hr ?_
    filter_upwards [edge_limit h.meas h.alt ho (lowerCut g),volume.ae_ne (1:I)] with y hy hn'
    intro hh
    have hl : bCut f ≤ 1 - inverseTrace g y :=
      sub_le_sub_left (le_upper_cut (lt_of_le_of_ne y.2.2 hn')) _
    have hb : (edgeInv f:ℝ) ≤ inverseTrace g y := inverseTrace_mono g hh.le
    have hq : 1 - inverseTrace g y ≤ q f := by
      linarith only [hb,edge_lower_bound h hn hu hv,tpos h]
    rw [shortArea_cut (flipOuter_meas h.meas) (flipOuter_alt h.alt) hm] at hy
    have hs := hy.trans (sharp_cost h hu hl hq)
    change t f*(1-t f)-area g - t f*(1-inverseTrace g y) ≤
      aCut f*(upperCut f-(1-inverseTrace g y)) - (upperCut f-q f)*(aCut f-t f) at hs
    change 1-q f+t f-area g/(aCut f-t f) ≤ inverseTrace g y
    rw [sub_le_comm,le_div_iff₀ (sub_pos.mpr hu)]
    unfold aCut at hs ⊢
    linarith only [hs]
  change 1-(edgeInv f:ℝ) ≤ q f-t f+area g/(aCut f-t f)
  linarith only [he]

#print axioms edge_lower_bound
#print axioms sharp_edge
end Colouring.Continuum
