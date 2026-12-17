module

public import ActiveWeight
public import ActivePrice

@[expose] public section


open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal ZPlateau
variable {f : Rule} {w : I}

theorem adjusted (h : Selected f) (htw : lowerCut (flipOuter f) ≤ w) (hw : (w:ℝ) < 1/2)
    (r : I) (hr : (r:ℝ) ≤ t f) :
    let U := 1-(w:ℝ)-t f
    let B := area (flipOuter f)
    let a := volume.real (traceStrip f w)
    active f (lowerCut (flipOuter f)) w ≤
      a*(B/U+max (U-t f) (-(r:ℝ)^2/(2*(t f+B/U)))) +
        Child.highTriangle f (density f w) w r / t f := by
  intro U B a
  let c := lowerCut (flipOuter f)
  let K := B/U+max (U-t f) (-(r:ℝ)^2/(2*(t f+B/U)))
  let S := traceStrip f w
  have hm := strip_meas h.alt w
  have hb : 0 ≤ B := area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  have hu : 0 < U := by unfold U; linarith only [show t f ≤ (w:ℝ) from htw,hw]
  have hi : Integrable (fun p : I × I => missing f r p.2) volume :=
    (missing_int h.meas r).comp_snd volume
  have hv : (∫ p in S, K + missing f r p.2 / t f) =
      a*K + Child.highTriangle f (density f w) w r / t f := by
    erw [integral_add (integrable_const _) (hi.div_const (t f)).integrableOn,
      setIntegral_const,smul_eq_mul,integral_div,missing_weight h.meas h.alt]
  apply le_trans _ hv.le
  apply setIntegral_mono_on_ae (((H_int h.meas c).add (Collapse.byOut h.meas).int).sub
    (integrable_const _)).integrableOn ((integrable_const K).add (hi.div_const _)).integrableOn hm
  filter_upwards [price_paid h r,active_product h,active_cap h (w:=w) (by linarith)] with p hp ha hc
  intro hS
  have hn : 0 ≤ 1-Collapse.n f p := sub_nonneg.mpr measureReal_le_one
  exact price_point (tpos h) hu hb r.2.1 hr (missing_nonneg f r p.2) hn
    (active_height h.meas h.alt c p) (sub_le_sub_right (hc hS) _) ha hp

theorem strong (h : Selected f) (ht : 0.365 ≤ t f)
    (htw : lowerCut (flipOuter f) ≤ w) (hw : (w:ℝ) ≤ 0.373) :
    let k := 1-2*(w:ℝ)
    let U := 1-(w:ℝ)-t f
    let a := volume.real (traceStrip f w)
    let B := area (flipOuter f)
    let L := Child.highLoss f w k
    let l := 1-(w:ℝ)-0.28
    active f (lowerCut (flipOuter f)) w ≤
      a*(B/U+max (U-t f) (-(0.28^2)/(2*(t f+B/U)))) +
      (a*Real.sqrt (0.28*L/(k*(1-(k+0.04)/l))) + max (w:ℝ) (a/l)/0.04*L)/t f := by
  let r : I := ⟨0.28, by norm_num, by norm_num⟩
  have hr : (r:ℝ) = 0.28 := rfl
  have hl : 0.365 ≤ (w:ℝ) := ht.trans htw
  have hh := Child.high_triangle (q:=w) (r:=r) (k:=1-2*(w:ℝ)) (α:=0.04)
    h.meas h.alt (density_meas h.alt w) (density_range h.alt w)
    (by linarith) (by norm_num) (by linarith) (by linarith)
  dsimp only at hh
  rw [density_mass h.alt] at hh
  exact (adjusted h htw (by linarith) r (le_trans (show (r:ℝ) ≤ 0.365 by rw [hr]; norm_num) ht)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hh (tpos h).le))

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.strong
