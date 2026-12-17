module

public import TreeProjectionData
public import TreeProjectionRatio
public import TreeReverse

@[expose] public section


/-! The terminal edge and its inverse are measured in the original
projection coordinates. In particular X need not be attained at e. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule} {e X : I}

theorem area_ge_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {w : I} (hw : w ≤ lowerCut f) {x : ℝ}
    (hx : ∀ i : I, w < i → x ≤ (upperTrace f i:ℝ)) :
    (x-q f)*(q f-(w:ℝ)) ≤ area f := by
  let S := Ioo w (lowerCut f)
  have he : (∫ i in Iio (lowerCut f), S.indicator (fun _ => x-q f) i) ≤ area f := by
    refine setIntegral_mono_on_ae ((integrable_const _).indicator measurableSet_Ioo).integrableOn
      (width_int hf ha).integrableOn measurableSet_Iio ?_
    filter_upwards [width_trace hf ha h,width_range hf ha h] with i hi hr
    intro l
    by_cases hm : i ∈ S
    · rw [indicator_of_mem hm,hi l]
      exact sub_le_sub_right (hx i hm.1) _
    rw [indicator_of_notMem hm]
    exact (hr l).1
  have hh : S ⊆ Iio (lowerCut f) := fun _ h' => h'.2
  rw [setIntegral_indicator (show MeasurableSet S from measurableSet_Ioo),
    inter_eq_self_of_subset_right hh,setIntegral_const,smul_eq_mul,massIoo hw,mul_comm] at he
  exact he

namespace PositiveProjection

variable (p : PositiveProjection f e X) (h : Selected f)

include p

theorem edge_q : e < lowerCut f := by
  have he := p.edge
  have ht : 0 ≤ t f := (lowerCut (flipOuter f)).2.1
  exact (show (e:ℝ) < q f from by linarith only [he,ht])

theorem X_le_trace (ha : Alternating f) (i : I) (hi : e < i) : X ≤ upperTrace f i := by
  by_contra! h'
  obtain ⟨y,hy,hy'⟩ := p.x_lower _ h'
  exact hy'.not_ge (upperTrace_mono ha (hy.trans hi).le)

include h

theorem X_ge_q : q f ≤ (X:ℝ) := by
  obtain ⟨y,hy,hy'⟩ := exists_between (show (0:I) < e from
    (p.b_pos h).trans_le p.edge_lower)
  exact (lowerCut_le_upperTrace f hy).trans (p.x_upper _ hy')

theorem budgets : Sharp.BandData (q f) (t f) (u f) (aCut f) (bCut f)
    (area f) (area (flipOuter f)) e X (j f+H f) := by
  obtain ⟨k,hk,_⟩ := binary_root
  have hj : H f ≤ j f := h.localization.2.2.2.2.2.2
  have h₀ : j f ≤ q f*t f*u f := (qt h).2.2.2.2.1
  refine ⟨tpos h,p.less,rfl,h.cuts.2.2.1,by linarith only [h.cuts.2.2.2.2.1],
    by linarith only [h.cuts.2.2.2.2.2],p.orient.1,p.b_pos h,p.orient.2,
    area_nonneg h.meas h.alt h.min,area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min),hk.base_lower.trans_le (Intermediate.attained h hk),
    by linarith only [hj,h₀],p.area_bound,p.total_bound,?_,p.edge_bound,p.X_ge_q h,?_⟩
  · rw [aCut,sub_sub_cancel]
    exact area_ge_trace h.meas h.alt h.min (w := bRank f) p.orient.2.le (p.r_after h)
  exact area_ge_trace h.meas h.alt h.min p.edge_q.le (fun i hi => p.X_le_trace h.alt i hi)

theorem final_rectangle :
    ∀ᵐ r : I×I, X < r.1 → upperCut (flipOuter f) < (r.2:ℝ) → threshold f r = 1 := by
  have hL := upperCut_lt h.alt p.positive
  have hM := upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos p.positive)
  filter_upwards [plateau_sign h.meas h.alt h.min hL hM] with r hr
  intro hx hy
  have hh : (e:ℝ) ≤ inverseTrace f r.1 := by
    have hu := measureReal_mono (μ:=volume) (show Iio e ⊆ {y | upperTrace f y ≤ r.1}
      from fun y i => (p.x_upper _ i).trans hx.le)
    rw [massIio] at hu
    exact hu
  exact hr.mpr (by linarith only [hh,p.edge_inv _ hy])

theorem X_ge_cut : upperCut f ≤ (X:ℝ) := by
  by_contra! hz
  let L : I := ⟨upperCut f,upperCut_box f⟩
  let M : I := ⟨upperCut (flipOuter f),upperCut_box _⟩
  have ht : X < L := hz
  have he := p.final_rectangle h
  rw [Measure.volume_eq_prod] at he
  have h₀ : volume (Ioo X L) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne'
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod he))
  have hm : M < 1 := upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos p.positive)
  obtain ⟨y,hy,hy'⟩ := high_hit hm hx'
  have hu := (threshold_le_upperTrace f x hy.2).trans_lt (upper_before_cut h.alt (x:=x) hx.2)
  exact hu.ne (hy' hx.1 hy.1)

end PositiveProjection
end Colouring.Continuum
