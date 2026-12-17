module

public import TreeCollapseRect

@[expose] public section


/-! F03. The exact collapse loss before using the ordered-pair test
on the common square. The residual positive part cancels just one
of the cross terms. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

lemma masked {F : I × I → ℝ} (u v : I) (p : I × I) :
    (rect u v).indicator F p = start u p.1*start v p.2*F p := by
  by_cases hu : p.1 < u <;> by_cases hv : p.2 < v <;>
    simp [rect,start,indicator,hu,hv]

lemma shift_pair {F : I × I → ℝ} (h : Integrable F volume) (s u : I) :
    (∫ p : I × I, shift s u p.1*shift s u p.2*F p) =
      ((u:ℝ)/s)^2*square s s F - ((u:ℝ)/s)*(square s u F + square u s F) +
        square u u F := by
  let c := (u:ℝ)/s
  let G := fun v w => (rect v w).indicator F
  have ig (v w : I) : Integrable (G v w) volume := h.indicator (rect_meas _ _)
  have he (v w : I) : (∫ p, G v w p) = square v w F := integral_indicator (rect_meas v w)
  have hx (p : I × I) : shift s u p.1*shift s u p.2*F p =
      c^2*G s s p - c*(G s u p + G u s p) + G u u p := by
    unfold G shift c
    simp only [masked]
    ring
  have hi : Integrable (fun p => G s u p + G u s p) volume := (ig s u).add (ig u s)
  have hh : Integrable (fun p => c^2*G s s p-c*(G s u p+G u s p)) volume :=
    ((ig s s).const_mul _).sub (hi.const_mul _)
  simp_rw [hx]
  rw [integral_add hh (ig u u),integral_sub ((ig s s).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (ig s u) (ig u s),he,he,he,he]

def changeScore (f : Rule) (τ : ℝ) (s : I) :=
   ∫ p, power₄ (W (shift s (t f))) p * payoff τ (event f) p

def baseline (f : Rule) (τ : ℝ) :=
  (t f:ℝ)^2*base f τ - (t f:ℝ)*((q f:ℝ)-(1-τ))*area (flipOuter f) -
    (t f:ℝ)*((t f:ℝ)-(1-τ))*commonArea f

theorem reduction (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    changeScore f τ s = square (t f) (t f) (edge τ f) - baseline f τ -
      (t f:ℝ)*penalty f τ := by
  have st := (t_above a hs).le
  have hp : (0:ℝ) < s := s_pos a hs
  rw [changeScore,expansion a.meas a.best (bshift s (t f)) (shift_zero (s_pos a hs))
    (no_quartic a st),mixed_integral a hs,shift_pair (bedge a.meas τ).int,small_rect a hs,
    left_rect a hs,right_rect a hs,baseline]
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hp.ne',mul_add,← mul_assoc,div_mul_cancel₀ _ hp.ne',
    ← mul_assoc,div_mul_cancel₀ _ hp.ne']
  ring

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.reduction
