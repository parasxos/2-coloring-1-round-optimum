module

public import StrictMatchIntegral

@[expose] public section


/-! K05 and K09. The capped estimate and the full cubic envelope on the remaining shells. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r) (hl:cEdge g r < σ l)
include a hl
lemma last_absolute (hu : gap g/coreK g r ≤ 0.813) (y : I) (hy : y ∈ J g l) :
    remPrice g r l y ≤ lastPrice (coreK g r) (gap g) (riseH g r l) (rows g l) (β g l) /
      β g l * M g l y + WeightedLayer.total g := by
  have hp := a.positive
  have he : gap g ≤ coreK g r := by linarith only [hp,(div_le_iff₀ hp).mp hu]
  exact last_chord (show 0 ≤ gap g from sub_nonneg.mpr a.pins.order.le) he
    (show 0 ≤ riseH g r l from sub_nonneg.mpr hl.le)
    (M_pos a.pins.state.meas (core_le a hl) y) (M_le a hy) (T_nn g l y)
    (k_rows a.pins.state.meas a.pins.state.alt hy.2)

lemma last_capped (he : WeightedLayer.total g ≤ gap g*(coreK g r-gap g)) (y : I) (hy : y ∈ J g l) :
    remPrice g r l y ≤ rows g l*max (β g l-riseH g r l) 0/β g l*M g l y+0 := by
  rw [add_zero]
  exact last_cap (show 0 ≤ riseH g r l from sub_nonneg.mpr hl.le) he
    (M_pos a.pins.state.meas (core_le a hl) y) (M_le a hy) (T_nn g l y)
    (k_rows a.pins.state.meas a.pins.state.alt hy.2)

lemma beta_range : 0 ≤ β g l ∧ β g l ≤ coreK g r+riseH g r l :=
  ⟨sub_nonneg.mpr (cols_cap _ (core_le a hl)),
    (sub_le_self _ (show 0 ≤ cols g l from measureReal_nonneg)).trans_eq (span_id a _)⟩

lemma active_corner (he : WeightedLayer.total g ≤ gap g*(coreK g r-gap g))
    (hs : 0 < billTrace g r l-basePrice g r (σ l)) :
    billTrace g r l-basePrice g r (σ l) ≤ -coreK g r*α g l*β g l+
      Large.firstPrice (gap g) (riseH g r l) (cols g l) (α g l)*β g l+
      rows g l*max (β g l-riseH g r l) 0*α g l := by
  simpa only [mul_zero,sub_zero] using trace_corner a hl (last_capped a hl he)
    (by simpa only [mul_zero,sub_zero] using hs)

theorem trace_bound (hd : 0.19 ≤ gap g/coreK g r) (hu : gap g/coreK g r ≤ 0.813)
    (he : WeightedLayer.total g ≤ gap g*(coreK g r-gap g)) :
    billTrace g r l ≤ basePrice g r (σ l) + (coreK g r)^3 * max 0.0197 ((gap g/coreK g r)^2/4) +
      (coreK g r+riseH g r l)*WeightedLayer.total g ∧
    ((cEdge g r:ℝ)+coreK g r*Matching.L (gap g/coreK g r) ≤ (σ l:ℝ) →
      billTrace g r l ≤ basePrice g r (σ l) + coreK g r*gap g^2/4) := by
  have hp := a.positive
  have hh : 0 ≤ riseH g r l := sub_nonneg.mpr hl.le
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hl)).trans_eq (span_id a l)
  have hv := beta_range a hl
  have hd' : 0 ≤ gap g := sub_nonneg.mpr a.pins.order.le
  have h₁ : α g l = coreK g r+riseH g r l-rows g l := by rw [α,span_id a]
  have h₂ : coreK g r+riseH g r l-β g l = cols g l := by rw [β,span_id a,sub_sub_cancel]
  constructor
  · have hs : billTrace g r l-basePrice g r (σ l)-Strip.L g l*WeightedLayer.total g ≤ (coreK g r)^3*G (gap g/coreK g r) := by
      apply scale_absolute hp hd hu hh hr hr' hv.1 hv.2
      rw [← h₁,h₂]
      exact trace_corner a hl (last_absolute a hl hu)
    rw [span_id a,G] at hs
    linarith only [hs]
  intro hw
  have hw' : coreK g r*Matching.L (gap g/coreK g r) ≤ riseH g r l := by
    unfold riseH
    linarith only [hw]
  have hs : billTrace g r l-basePrice g r (σ l) ≤ coreK g r*gap g^2/4 := by
    refine scale_capped hp hd' hh hr hr' hv.1 hv.2 ?_ hw'
    rw [← h₁,h₂]
    exact active_corner a hl he
  linarith only [hs]


theorem trace_small (hu : gap g/coreK g r ≤ 0.30) :
    billTrace g r l ≤ basePrice g r (σ l) + coreK g r^3*GH (gap g/coreK g r) +
      (coreK g r + riseH g r l)*WeightedLayer.total g := by
  have hp := a.positive
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hl)).trans_eq (span_id a l)
  have hv := beta_range a hl
  have hd : 0 ≤ gap g/coreK g r:=div_nonneg (sub_nonneg.mpr a.pins.order.le) hp.le
  have hh : 0 ≤ riseH g r l:=sub_nonneg.mpr hl.le
  have h₁ : α g l = coreK g r+riseH g r l-rows g l := by rw [α,span_id a]
  have h₂ : coreK g r+riseH g r l-β g l = cols g l := by rw [β,span_id a,sub_sub_cancel]
  have hs : billTrace g r l-basePrice g r (σ l)-Strip.L g l*WeightedLayer.total g ≤
      coreK g r^3*GH (gap g/coreK g r) := by
    apply scale_small hp hd hu hh hr hr' hv.1 hv.2
    rw [← h₁,h₂]
    exact trace_corner a hl (last_absolute a hl (hu.trans (by norm_num)))
  rw [span_id a] at hs
  linarith only [hs]

#print axioms trace_small
#print axioms trace_bound


end Colouring.Continuum.Residual.Arms.Step
