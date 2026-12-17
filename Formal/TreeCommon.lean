module

public import SharpEdgeWidth
public import TreeEndpoints
public import LowCritical
public import LowTransfer
public import StrictLowFinal

@[expose] public section


/-! A short terminal interval forces the entire opposite low area to vanish.
This uses the mixed Hessian test on the full short interval. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f : Rule} {e X m s : I}

theorem ProjectionEstimates.activeProjection (a : ProjectionEstimates f e X m) :
    ActiveProjection f e X m := by
  obtain ⟨g,hg,hq,ht,_,_,hr,hv,_,hc⟩ := a.replace
  exact ⟨a,hc,a.active hg hq ht hr hv hc⟩

namespace ActiveProjection
variable (a : ActiveProjection f e X m)
include a

theorem short_flat (hb : 1-(m:ℝ) < bCut f) :
    ∀ᵐ i, i < σ m → upperTrace (flipOuter f) i = lowerCut (flipOuter f) := by
  refine a.common_low le_rfl (a.short_zero hb) (Eventually.of_forall fun i hi => ?_)
  have hv := a.v_cap (hi.trans_le (show σ m ≤ lowerCut (flipOuter f) from a.low))
  linarith only [hv,a.Xlow,(a.short_gap hb).1]

theorem short_eq_t (hb : 1-(m:ℝ) < bCut f) : 1-(m:ℝ) = t f := by
  let c := a.sel
  have hf := flipOuter_meas c.meas
  have ha := flipOuter_alt c.alt
  have h := flipOuter_minimal c.meas c.min
  have hs : σ m ≤ lowerCut (flipOuter f) := a.low
  have h₀ : (∫ i in Iio (σ m), width (flipOuter f) i) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [a.short_flat hb,width_trace hf ha h] with i hi hi' l
    rw [hi' (lt_of_lt_of_le l hs),hi l,q,sub_self]; rfl
  have h₁ : area (flipOuter f) ≤ (t f-(1-(m:ℝ)))*(u f-(1-(m:ℝ))) := by
    rw [area,initial_split (width_int hf ha) hs,h₀,zero_add]
    let S := Ioo (σ m) (lowerCut (flipOuter f))
    have he : (∫ _ in S, u f-(1-(m:ℝ))) = (t f-(1-(m:ℝ)))*(u f-(1-(m:ℝ))) := by
      rw [setIntegral_const,smul_eq_mul,show volume.real S = _ from massIoo hs]
      rfl
    rw [← he]
    refine setIntegral_mono_on_ae (width_int hf ha).integrableOn
      (integrable_const _).integrableOn measurableSet_Ioo ?_
    filter_upwards [width_trace hf ha h] with i hi l
    rw [hi l.2]
    change (upperTrace (flipOuter f) i:ℝ)-t f ≤ _
    rw [u]
    linarith only [a.v_cap l.2]
  apply le_antisymm a.low
  by_contra! h'
  linarith only [h₁,a.short_product hb,
    mul_pos (sub_pos.mpr h') (sub_pos.mpr (a.short_gap hb).1)]

theorem full_low (hb : t f ≤ bCut f) : 1-(m:ℝ) = t f ∧ area (flipOuter f) = 0 := by
  have ht : 1-(m:ℝ) = t f :=
    le_antisymm a.low (le_of_not_gt fun h => h.ne (a.short_eq_t (h.trans_le hb)))
  have he : t f ≤ t f-area (flipOuter f)/(u f-((X:ℝ)-q f)) :=
    (ht.symm.trans a.length).trans_le (min_le_right _ _)
  have hp : 0 < u f-((X:ℝ)-q f) := by rw [u]; linarith only [a.Xhigh]
  have hn := (div_le_iff₀ hp).mp (show area (flipOuter f)/(u f-((X:ℝ)-q f)) ≤ 0 by linarith only [he])
  rw [zero_mul] at hn
  exact ⟨ht,le_antisymm hn
    (a.proj.budgets a.sel).Bp⟩

theorem simultaneous {s : I} (hp : 0 < s) (hs : s ≤ σ m)
    (hr : ∀ᵐ i, i < s → upperTrace f i = lowerCut f)
    (hv : ∀ᵐ i, i < s → upperTrace (flipOuter f) i = lowerCut (flipOuter f)) :
    ∃ g, EndTrial f g e X s m := by
  obtain ⟨g,b,c,d,hq,ht,hl,hr',hk⟩ := a.represent hp hs ((hr.and hv).mono
    fun _ hi h => ⟨hi.1 h,hi.2 h⟩)
  exact ⟨g,a,b,c,d,hq,ht,hl,hr',hk,hs⟩

theorem full_trial (hb : t f ≤ bCut f) : ∃ g, EndTrial f g e X (σ m) m := by
  have hz := (a.full_low hb).2
  refine a.simultaneous a.positive le_rfl (a.flat_of_B hz) ?_
  have he := zero_area_trace (flipOuter_meas a.sel.meas) (flipOuter_alt a.sel.alt)
    (flipOuter_minimal a.sel.meas a.sel.min) hz
  exact he.mono fun _ hi h => (hi (lt_of_lt_of_le h (show σ m ≤ lowerCut (flipOuter f)
    from a.low))).2

theorem any_trial : ∃ g s, EndTrial f g e X s m := by
  obtain ⟨r,hp,hs,hr⟩ := a.initial
  obtain ⟨y,hy,hy'⟩ : ∃ y : I, 0 < y ∧ (upperTrace (flipOuter f) y:ℝ) < 1-upperCut f := by
    by_contra! h
    let x : I := ⟨1-upperCut f,sub_nonneg.mpr (upperCut_box f).2,
      sub_le_self _ (upperCut_box f).1⟩
    have he : x ≤ lowerCut (flipOuter f) := le_iInf fun y => le_iInf fun hy => h y hy
    have he' : 1-upperCut f ≤ t f := he
    linarith only [he',a.Xlow,a.Xhigh]
  have hv : ∀ᵐ i, i < min r y → upperTrace (flipOuter f) i = lowerCut (flipOuter f) :=
    a.common_low ((min_le_left r y).trans hs)
      (hr.mono fun _ hi h => hi (h.trans_le (min_le_left _ _)))
      (Eventually.of_forall fun _ h => le_trans
        (upperTrace_mono (flipOuter_alt a.sel.alt) (h.le.trans (min_le_right _ _))) hy'.le)
  obtain ⟨g,hg⟩ := a.simultaneous (lt_min hp hy) ((min_le_left _ _).trans hs)
    (hr.mono fun _ hi h => hi (h.trans_le (min_le_left _ _))) hv
  exact ⟨g,_,hg⟩

#print axioms full_trial
#print axioms any_trial
end ActiveProjection
end Colouring.Continuum
