module

public import LargeCharge
public import StrictLargeTotal
public import TreeLargeActual

@[expose] public section


/-! A12. Integrating down to the matching interval and recombining
the low class with the unchanged pure prefix. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

open Scalar

include a b
lemma integrated_charge (hd : 0.08 < q f-t f) (hl : (l:ℝ) ≤ t g) :
    score g g (σ l) ≤ (3+Sharp.κ₀)/8 * (1-2*t g)^4 +
      (prim f g (σ l) - prim f g (edge g)) +
      (t g-(l:ℝ))*(u g)^3*GD ((q g-t g)/u g) +
      (u g)^2*Scalar.charge ((q g-t g)/u g)*area f := by
  obtain ⟨hlow,hup,he,_⟩ := actual_guards a b hd
  have hp := upos a.term.sel
  have ha := area_nonneg a.active.sel.meas a.active.sel.alt a.active.sel.min
  have hn : 0 ≤ (q g-t g)/u g := by linarith only [hlow]
  have hL : 0 ≤ Matching.L ((q g-t g)/u g) := by unfold Matching.L; positivity
  have hx : edge g ≤ σ l := unitInterval.symm_le_symm.mpr hl
  have hA := actual_int a.flat.meas
  have hB := baseline_int f g
  let k := (u g)^3*GD ((q g-t g)/u g)
  have hk : u g*(q g-t g)^2/4 ≤ k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hp.le 3))
    exact le_of_eq (by field_simp)
  have hc := capped_charge (hA.sub hB) hx hp.le ha hL (k:=k) (by
    filter_upwards [actual_bound a b hlow hup he] with w hw hw'
    obtain ⟨hu,hv⟩ := hw hw'
    change actual g w - baseline f g w ≤ _ ∧ (_ → actual g w - baseline f g w ≤ _)
    change actual g w ≤ baseline f g w + k + _ at hu
    exact ⟨by linarith only [hu],fun h => by linarith only [hv h,hk]⟩)
  erw [integral_sub hA.integrableOn hB.integrableOn,baseline_integral f g hx] at hc
  rw [score_interval a.flat.meas (a.term.sel.orient.trans (left_core a.term.sel).le) hx]
  have hw : (σ l:ℝ) - edge g = t g-l := by
    change 1-(l:ℝ)-(1-t g) = _
    ring
  rw [hw] at hc
  unfold k at hc
  unfold Scalar.charge lstar
  linarith only [hc,match_scale a.term.sel]

omit a b in
lemma matching_id (g : Rule) (f : Rule) :
    (3+Sharp.κ₀)/8 - (3+Sharp.κ₀)/8*(1-2*t g)^4 -
      (t g*(1-(t g)^2) - (t g)^2*(1-t g)^2 + t g*(1-t g)^3 +
        (t g)^2*((q g-t g)*u g-area f)) - (prim f g 1 - prim f g (edge g)) =
    t g*Sharp.κ₀*(1-t g)*((1-t g)^2+(t g)^2) -
      ((t g)^2*(u g*t g/3+u g*(q g-t g)/2)-(t g)^2*area f/2) := by
  simp only [prim,u,edge,unitInterval.coe_symm_eq,t,q]
  ring

include c
theorem prefix_bound (hd : 0.08 < q f-t f) (hl : (l:ℝ) < t f) : AtPrefix f l := by
  refine normalized a b hd c hl (to_integrated a ?_)
  have hu := pure_total a b c
  rw [baseline_integral f g (σ l).2.2,show ((1:I):ℝ)=1 from rfl] at hu
  have hc := integrated_charge a b hd (hl.le.trans_eq a.t_eq.symm)
  rw [← a.t_eq,← a.q_eq,← a.u_eq]
  linarith only [hc,hu,matching_id g f,lower a b c]

#print axioms integrated_charge
#print axioms prefix_bound
end Colouring.Continuum.Large
