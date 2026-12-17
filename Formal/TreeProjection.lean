module

public import TreeProjectionArea

@[expose] public section


/-! P08 and the geometric input to P09. The same terminal width
simultaneously produces the lower zero rectangle and a subset of
the upper plateau. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule} {e X m : I}

theorem Selected.lower_sign (h : Selected f) :
    ∀ᵐ r : I×I, r.1 < lowerCut (flipOuter f) → r.2 < lowerCut f →
      (0 < threshold f r ↔ 1 < (upperTrace f r.2:ℝ)+upperTrace (flipOuter f) r.1) := by
  filter_upwards [low_sign h.meas h.alt h.response,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (weight_bounds (flipOuter_meas h.meas) (flipOuter_alt h.alt)
        (flipOuter_minimal h.meas h.min)),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (weight_bounds h.meas h.alt h.min)] with r hs ha hb
  intro hx hy
  change 0 < threshold f r ↔ wL f r.2 + wL (flipOuter f) r.1 < 1 at hs
  rw [hs,hb.2 hy,ha.2 hx]
  constructor <;> intro h' <;> linarith only [h']

namespace PositiveProjection

variable (p : PositiveProjection f e X) (h : Selected f)
include p h

theorem V_cap {x : I} (hx : (x:ℝ) < terminalLength f X) :
    (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (X:ℝ) := by
  have hh := p.budgets h
  have hd : 0 < u f-((X:ℝ)-q f) := by linarith only [hh.Xsmall,hh.up]
  have hx' := (lt_min_iff.mp hx).2
  have hs : (x:ℝ) < t f := hx'.trans_le (sub_le_self _ (div_nonneg hh.Bp hd.le))
  have ha := area_ge_trace (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (w := x) (x := (upperTrace (flipOuter f) x:ℝ)) hs.le
    (fun _ hl => upperTrace_mono (flipOuter_alt h.alt) hl.le)
  change (_ - t f)*(t f-(x:ℝ)) ≤ _ at ha
  have hb := (div_lt_iff₀ hd).mp (lt_sub_comm.mp hx')
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hs)
  unfold u at hb
  linarith only [ha,hb]

theorem lower_rectangle (hm : 1-(m:ℝ) = terminalLength f X) :
    ∀ᵐ r : I×I, r.1 < σ m → r.2 < e → threshold f r = 0 := by
  filter_upwards [h.lower_sign] with r hr
  intro hx hy
  have hv : (r.1:ℝ) < terminalLength f X := lt_of_lt_of_eq hx hm
  have hh := p.budgets h
  have hd : 0 < u f-((X:ℝ)-q f) := by linarith only [hh.Xsmall,hh.up]
  have hs : (r.1:ℝ) < t f :=
    (lt_min_iff.mp hv).2.trans_le (sub_le_self _ (div_nonneg hh.Bp hd.le))
  have hu : (upperTrace f r.2:ℝ) ≤ X := p.x_upper r.2 hy
  exact le_antisymm (le_of_not_gt fun hl =>
    (hr hs (hy.trans p.edge_q)).mp hl |>.not_ge
      (by linarith only [hu,p.V_cap h hv])) (threshold f r).2.1

theorem estimates : ∃ m : I, ProjectionEstimates f e X m := by
  have hh := p.budgets h
  have hr := hh.lower_length
  have h₀ : 0 < terminalLength f X := lt_min (p.b_pos h)
    ((mul_pos (by norm_num : (0:ℝ) < 0.67) (tpos h)).trans hr)
  have hd : 0 < u f-((X:ℝ)-q f) := by linarith only [hh.Xsmall,hh.up]
  have hl : terminalLength f X ≤ t f :=
    (min_le_right _ _).trans (sub_le_self _ (div_nonneg hh.Bp hd.le))
  have hb : terminalLength f X ≤ bCut f := min_le_left _ _
  let m : I := ⟨1-terminalLength f X,sub_nonneg.mpr (hl.trans (lowerCut _).2.2),
    sub_le_self _ h₀.le⟩
  have hm : 1-(m:ℝ) = terminalLength f X := sub_sub_cancel _ _
  have hv : upperCut (flipOuter f) ≤ (m:ℝ) := by
    unfold bCut at hb
    linarith only [hb,hm]
  have hx : (X:ℝ) < upperCut (flipOuter f)-0.06*u f := by
    have he := hh.Xgap
    rw [bCut,sub_sub_cancel] at he
    exact he
  refine ⟨m,h,p,hm,hm.le.trans hl,hv,show (m:ℝ)<1 by linarith only [hm,h₀],
    p.X_ge_cut h,hh.Xhigh,hx,p.final_rectangle h,p.lower_rectangle h hm,p.b_pos h,
    hh.ratio,hh.bcap,hh.acap,hh.area_cap,hh.Bcap,hh.Xbound,?_,?_⟩
  · rw [hm,terminalLength]
    intro hx
    exact lt_min (hr.trans ((min_lt_iff.mp hx).resolve_left (lt_irrefl _))) hr
  rw [hm,terminalLength]
  intro hx
  exact hh.short ((min_lt_iff.mp hx).resolve_left (lt_irrefl _))

end PositiveProjection
#print axioms PositiveProjection.estimates
end Colouring.Continuum
