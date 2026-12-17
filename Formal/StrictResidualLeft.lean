module

public import StrictResidualTransfer

@[expose] public section


/-! R09. Retaining the outgoing cost at a low mark sharpens the first exterior chord. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


def firstPrice (g : Rule) (l:I) :=
  cols g l*max (α g l-height g l) 0 +
    ∫ ξ in Strip.band g, max (α g l-height g l-ri g l ξ) 0

def firstGain (g:Rule) (l y:I) :=
  (nA g l y-height g l)*ri g l y - row (small g) (σ l) (Fwd g l) y

lemma bit_cost {x y z p : ℝ} (hz : z≤y) (hp : p∈Icc (0:ℝ) 1) :
    x*p-p*y ≤ max (x-z) 0 := by
  linarith only [mul_le_mul_of_nonneg_left hz hp.1,
    mul_le_mul_of_nonneg_left (le_max_left (x-z) 0) hp.1,
    mul_le_of_le_one_left (le_max_right (x-z) 0) hp.2]

lemma chord_pos {h x y : ℝ} (hh : 0≤h) (hx : 0≤x) (hy : x≤y) :
    y*max (x-h) 0 ≤ max (y-h) 0*x := by
  rcases le_total (x-h) 0 with e|e
  · rw [max_eq_right e,mul_zero]
    exact mul_nonneg (le_max_right _ _) hx
  rw [max_eq_left e,max_eq_left (show 0≤y-h by linarith)]
  linarith only [mul_nonneg hh (sub_nonneg.mpr hy)]

include a hl
lemma first_estimate (hα : 0<α g l) (hy : y∈J g l) :
    firstGain g l y ≤ firstPrice g l / α g l * nA g l y := by
  let t₀ := nA g l y - height g l
  let X := fun ξ => max (α g l-height g l-ri g l ξ) 0
  let I₀ := fun ξ => incomingTrace g l (y,ξ)
  let F₀ := fun ξ => Fwd g l (y,ξ)
  have hg := a.flat.meas
  have hn := nA_nn a hl y
  have hn' := nA_le a hy
  have hh : 0≤height g l := sub_nonneg.mpr hl.le
  have hi : Integrable I₀ volume := ((incoming_bd hg l).comp
    (measurable_const.prodMk measurable_id)).int
  have hf : Integrable F₀ volume := ((Fwd_bd hg l).comp
    (measurable_const.prodMk measurable_id)).int
  have hx : Integrable X volume := (((integrable_const _).sub (ri_bd hg l).int).sup
    (integrable_const _))
  have hb : (∫ ξ in Strip.band g, α g l*(t₀*I₀ ξ-F₀ ξ)) ≤
      ∫ ξ in Strip.band g, X ξ*nA g l y := by
    refine setIntegral_mono_on ((((hi.const_mul _).sub hf).const_mul _).integrableOn)
      (hx.mul_const _).integrableOn measurableSet_Ioo ?_
    intro ξ _
    have hv := bit_cost (x:=t₀) (prior_vs_cost hg a.flat.alt hy.2 ξ)
      (show I₀ ξ∈Icc (0:ℝ) 1 from ind_box _ _)
    refine (mul_le_mul_of_nonneg_left hv hα.le).trans ?_
    unfold X t₀
    rw [sub_sub,sub_sub (α g l)]
    exact chord_pos (add_nonneg hh (ri_nn g l ξ)) hn hn'
  rw [integral_const_mul,integral_sub (hi.const_mul _).integrableOn hf.integrableOn,
    integral_const_mul,integral_mul_const] at hb
  have hs : α g l*(t₀*row (lowerCut g) (σ l) (incomingTrace g l) y -
      row (lowerCut g) (σ l) (Fwd g l) y) ≤
      cols g l*max (α g l-height g l) 0*nA g l y := by
    have hc := i_rows hg a.flat.alt hy.2
    have hw : 0≤row (lowerCut g) (σ l) (incomingTrace g l) y :=
      integral_nonneg (fun _ => (ind_box _ _).1)
    have h₀ : 0≤row (lowerCut g) (σ l) (Fwd g l) y :=
      integral_nonneg (fun _ => Fwd_nn _ _ _)
    have hc' := mul_le_mul (le_max_left t₀ 0) hc hw (le_max_right _ _)
    unfold t₀ at *
    linarith only [mul_le_mul_of_nonneg_left hc' hα.le,mul_nonneg hα.le h₀,
      mul_le_mul_of_nonneg_left (chord_pos hh hn hn') (show 0≤cols g l from measureReal_nonneg)]
  rw [firstGain,ri,split_row a hl (incoming_bd hg l),split_row a hl (Fwd_bd hg l),
    div_mul_eq_mul_div,le_div_iff₀ hα]
  change ((nA g l y-height g l)*((∫ ξ in Strip.band g, I₀ ξ) + _) -
    ((∫ ξ in Strip.band g, F₀ ξ)+_))*_ ≤ _
  unfold firstPrice
  unfold X t₀ at hb
  unfold t₀ at hs
  linarith only [hb,hs]

#print axioms first_estimate


end Colouring.Continuum.Residual
