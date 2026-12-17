module

public import SharpLargeActual
public import SharpLargeIntegrated
public import SharpLargeScale

@[expose] public section


/-! A12. The two bounds on actual restrictions, with the smaller
constant from alt-large §2. Both hold at every one-sided trace. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

include a hl
lemma last_absolute (hu : gap g/u g ≤ 0.813) (y : I) (hy : y ∈ J g l) :
    residue f g l y ≤ lastPrice (u g) (gap g) (height g l) (rows g l) (β g l) /
      β g l * M g l y + area f := by
  have hp := upos a.term.sel
  have he : gap g ≤ u g := by linarith only [hp,(div_le_iff₀ hp).mp hu]
  exact last_chord (show 0 ≤ gap g from sub_nonneg.mpr a.term.sel.orient) he
    (show 0 ≤ height g l from sub_nonneg.mpr hl.le)
    (M_pos a.flat.meas (core_le a hl) y) (M_le a hy) (T_nn g l y)
    (k_rows a.flat.meas a.flat.alt hy.2)

lemma last_capped (he : area f ≤ gap g*(u g-gap g)) (y : I) (hy : y ∈ J g l) :
    residue f g l y ≤ rows g l*max (β g l-height g l) 0/β g l*M g l y+0 := by
  rw [add_zero]
  exact last_cap (show 0 ≤ height g l from sub_nonneg.mpr hl.le) he
    (M_pos a.flat.meas (core_le a hl) y) (M_le a hy) (T_nn g l y)
    (k_rows a.flat.meas a.flat.alt hy.2)

lemma beta_range : 0 ≤ β g l ∧ β g l ≤ u g+height g l :=
  ⟨sub_nonneg.mpr (cols_cap _ (core_le a hl)),
    (sub_le_self _ (show 0 ≤ cols g l from measureReal_nonneg)).trans_eq (height_id _ _)⟩

include b
lemma active_corner (he : area f ≤ gap g*(u g-gap g))
    (hs : 0 < trace g l-baseline f g (σ l)) :
    trace g l-baseline f g (σ l) ≤ -u g*α g l*β g l+
      firstPrice (gap g) (height g l) (cols g l) (α g l)*β g l+
      rows g l*max (β g l-height g l) 0*α g l := by
  simpa only [mul_zero,sub_zero] using trace_corner a b hl (last_capped a hl he)
    (by simpa only [mul_zero,sub_zero] using hs)

theorem trace_bound (hd : 0.19 ≤ gap g/u g) (hu : gap g/u g ≤ 0.813)
    (he : area f ≤ gap g*(u g-gap g)) :
    trace g l ≤ baseline f g (σ l) + (u g)^3 * max 0.0197 ((gap g/u g)^2/4) +
      (u g+height g l)*area f ∧
    ((edge g:ℝ)+u g*Matching.L (gap g/u g) ≤ (σ l:ℝ) →
      trace g l ≤ baseline f g (σ l) + u g*gap g^2/4) := by
  have hp := upos a.term.sel
  have hh : 0 ≤ height g l := sub_nonneg.mpr hl.le
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hl)).trans_eq (height_id g l)
  have hv := beta_range a hl
  have hd' : 0 ≤ gap g := sub_nonneg.mpr a.term.sel.orient
  have h₁ : α g l = u g+height g l-rows g l := by rw [α,height_id]
  have h₂ : u g+height g l-β g l = cols g l := by rw [β,height_id,sub_sub_cancel]
  constructor
  · have hs : trace g l-baseline f g (σ l)-Strip.L g l*area f ≤ (u g)^3*G (gap g/u g) := by
      apply scale_absolute hp hd hu hh hr hr' hv.1 hv.2
      rw [← h₁,h₂]
      exact trace_corner a b hl (last_absolute a hl hu)
    rw [height_id,G] at hs
    linarith only [hs]
  intro hw
  have hw' : u g*Matching.L (gap g/u g) ≤ height g l := by
    unfold height
    linarith only [hw]
  have hs : trace g l-baseline f g (σ l) ≤ u g*gap g^2/4 := by
    refine scale_capped hp hd' hh hr hr' hv.1 hv.2 ?_ hw'
    rw [← h₁,h₂]
    exact active_corner a b hl he
  linarith only [hs]

omit hl in
theorem actual_bound (hd : 0.19 ≤ (q g-t g)/u g) (hu : (q g-t g)/u g ≤ 0.813)
    (he : area f ≤ (q g-t g)*(u g-(q g-t g))) :
    ∀ᵐ w : I, edge g < w →
      actual g w ≤ baseline f g w + (u g)^3 * max 0.0197 (((q g-t g)/u g)^2/4) +
        (u g+((w:ℝ)-edge g))*area f ∧
      ((edge g:ℝ)+u g*Matching.L ((q g-t g)/u g) ≤ (w:ℝ) →
        actual g w ≤ baseline f g w + u g*(q g-t g)^2/4) := by
  filter_upwards [actual_trace a.flat.meas a.flat.alt] with w hw he'
  rw [hw]
  simpa only [height,unitInterval.symm_symm,gap] using
    trace_bound (l:=σ w) a b (by simpa only [unitInterval.symm_symm] using he') hd hu he

#print axioms trace_bound
#print axioms actual_bound
end Colouring.Continuum.Large
