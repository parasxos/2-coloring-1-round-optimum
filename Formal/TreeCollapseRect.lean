module

public import TreeCollapseEdge

@[expose] public section


/-! F03. Evaluate the two cross rectangles and their intersection.
The transpose uses only the common part of the positive-cell integral. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

def rect (u v : I) := Iio u ×ˢ Iio v
def square (u v : I) (F : I × I → ℝ) := ∫ p in rect u v, F p

lemma rect_meas (u v : I) : MeasurableSet (rect u v) :=
  measurableSet_Iio.prod measurableSet_Iio

lemma iterated {F : I × I → ℝ} (h : Integrable F volume) (u v : I) :
    square u v F = ∫ x in Iio u, ∫ y in Iio v, F (x,y) :=
  setIntegral_prod F h.integrableOn

lemma square_swap {F : I × I → ℝ} (hi : Integrable F volume) (u v : I) :
    square u v F = square v u (fun p => F (p.2,p.1)) := by
  have hj : Integrable (fun p : I × I => F (p.2,p.1)) volume :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  rw [iterated hi,iterated hj]
  have h : Integrable F ((volume.restrict (Iio u)).prod (volume.restrict (Iio v))) :=
    hi.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  exact integral_integral_swap h

lemma pos_int (hf : Measurable f) (ha : Alternating f) (τ : ℝ) :
    Integrable (positiveRow f τ) volume := by
  have h : Integrable (penFn f τ) ((volume : Measure I).prod (volume.restrict (Iio (q f)))) :=
    (pen_int hf ha τ).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact h.integral_prod_left

lemma cross_rect (a : CrossData f s τ) {u : I} (hu : u ≤ t f) :
    square u s (edge τ f) =
      (s:ℝ)*((u:ℝ)*base f τ - ((q f:ℝ)-(1-τ)) * (∫ x in Iio u, width (flipOuter f) x)
        + square u (q f) (penFn f τ)) := by
  let c := (q f:ℝ)-(1-τ)
  let F := fun x => base f τ - c*width (flipOuter f) x + positiveRow f τ x
  have hi := width_int (flipOuter_meas a.meas) (flipOuter_alt a.alt)
  have hc : Integrable (fun x => c*width (flipOuter f) x) volume := hi.const_mul c
  have hb : Integrable (fun x => base f τ - c*width (flipOuter f) x) volume :=
    (integrable_const _).sub hc
  have h₁ : (∫ x in Iio u, F x) =
      (u:ℝ)*base f τ - c * (∫ x in Iio u, width (flipOuter f) x)
        + square u (q f) (penFn f τ) := by
    unfold F
    rw [integral_add hb.integrableOn (pos_int a.meas a.alt τ).integrableOn,
      integral_sub (integrable_const _) hc.integrableOn,setIntegral_const,massIio,
      smul_eq_mul,integral_const_mul,iterated (pen_int a.meas a.alt τ)]
    rfl
  have he := cross_edge a
  rw [Measure.volume_eq_prod] at he
  rw [iterated (bedge a.meas τ).int,← h₁,← integral_const_mul]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  intro hi'
  have hu' : x < t f := lt_of_lt_of_le hi' hu
  have es : (∫ y in Iio s, edge τ f (x,y)) = ∫ _ in Iio s, F x := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [hx] with y hy
    exact fun h => hy hu' h
  rw [es,setIntegral_const,massIio,smul_eq_mul]

lemma left_rect (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    square (t f) s (edge τ f) =
      (s:ℝ)*((t f:ℝ)*base f τ-((q f:ℝ)-(1-τ))*area (flipOuter f)+penalty f τ) := by
  have h : square (t f) (q f) (penFn f τ) = penalty f τ := pen_rect a.meas a.alt τ
  rw [cross_rect (cross_data a hs).1 le_rfl,h]
  rfl

lemma right_rect (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    square s (t f) (edge τ f) =
      (s:ℝ)*((t f:ℝ)*base f τ-((t f:ℝ)-(1-τ))*commonArea f+commonPenalty f τ) := by
  have h₁ : (fun p : I × I => edge τ f (p.2,p.1)) = edge τ (flipOuter f) :=
    funext fun _ => (edge_flip ..).symm
  have h₂ : (fun p : I × I => penFn f τ (p.2,p.1)) = penFn (flipOuter f) τ :=
    funext fun _ => (pen_flip ..).symm
  have he : square (t f) (q (flipOuter f)) (penFn (flipOuter f) τ) = commonPenalty f τ := by
    rw [← h₂,← square_swap (pen_int a.meas a.alt τ),iterated (pen_int a.meas a.alt τ)]
    rfl
  have hb : base (flipOuter f) τ = base f τ := by
    change τ^2 - ((t f:ℝ)-(1-τ))*((q f:ℝ)-(1-τ)) = _
    rw [mul_comm]
    rfl
  rw [square_swap (bedge a.meas τ).int,h₁,cross_rect (cross_data a hs).2
    (show t f ≤ t (flipOuter f) from a.orient),he,hb]
  rfl

lemma small_rect (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    square s s (edge τ f) = (s:ℝ)^2*base f τ := by
  have st := t_above a hs
  have ew : (∫ x in Iio s, width (flipOuter f) x) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [a.inverse_widths.2,(cross_data a hs).2.flat,volume.ae_ne (0:I)]
      with x hx he hi
    intro h
    change width (flipOuter f) x = 0
    rw [hx (lt_trans h st),he (lt_of_le_of_ne x.2.1 hi.symm) h,sub_self]
  have ep : square s (q f) (penFn f τ) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' (rect_meas _ _)]
    filter_upwards [low_sign a.meas a.alt a.response] with p hp
    intro h
    have hz := a.cuts.2.2.2.2.2.1 _ _ ((show (p.1:ℝ) < s from h.1).trans_eq hs) h.2
    have hn : τ ≤ wL f p.2+wR f p.1 := le_of_not_gt (fun e => (hp.mpr e).ne' hz)
    change max (τ-wL f p.2-wR f p.1) 0 = 0
    exact max_eq_right (by linarith only [hn])
  rw [cross_rect (cross_data a hs).1 st.le,ew,ep]
  ring

end Colouring.Continuum.Collapse

#print axioms Colouring.Continuum.Collapse.small_rect
#print axioms Colouring.Continuum.Collapse.right_rect
