module

public import StrictOneFlatTrace

@[expose] public section


/-! A11. Evaluate both curves in original units. The top correction follows without introducing a virtual top label. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


include a

lemma middle_width :
    (∫ x in Ioo (bRank f) (lowerCut g), width g x) = area f := by
  have he : (∫ x in Iio (bRank f), width g x) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [a.firstLow_term.flat,width_trace a.flat.meas a.flat.alt a.flat.opt] with x hx hw hs
    rw [hw (lt_of_lt_of_le hs (before a).le),hx (lt_of_lt_of_le hs a.b_first),q,sub_self];rfl
  rw [← a.area_left,area,initial_split (width_int a.flat.meas a.flat.alt) (before a).le,he,zero_add]

lemma empty_low : (∫ x in Iio (bRank f), curveProduct g x) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [curve,inverse_zero (lt_trans hx (before a)),side_before a hx,sub_self,zero_mul]

lemma empty_high : (∫ x in Ioi (edge g), curveProduct g x) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have he : σ x < lowerCut (flipOuter g) := unitInterval.symm_lt_comm.mp hx
  rw [curve,hi a ((left_core a.term.sel).trans hx),show ZPlateau.B g x = 0 from inverse_zero he,
    sub_self,mul_zero]

include b
lemma left_score : (∫ x in Ioo (bRank f) (lowerCut g), curveProduct g x) =
    bCut f*(u f*(q f-bCut f)-area f) := by
  have he : (∫ x in Ioo (bRank f) (lowerCut g), curveProduct g x) =
      ∫ x in Ioo (bRank f) (lowerCut g), bCut f*(u g-width g x) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [side a,width_trace a.flat.meas a.flat.alt a.flat.opt] with x hx hw h
    have hu := h.2.trans (left_core a.term.sel)
    rw [curve,inverse_zero h.2,hx h.1 hu,inverse a b h.1 hu,hw h.2]
    unfold ZPlateau.a tailWidth u
    ring
  rw [he,integral_const_mul,integral_sub (integrable_const _) (width_int a.flat.meas a.flat.alt).integrableOn,
    setIntegral_const,smul_eq_mul,massIoo (before a).le,middle_width a]
  change bCut f*((q g-bCut f)*u g-area f)=_
  rw [a.q_eq,a.u_eq,mul_comm (q f-bCut f)]

lemma middle_score : (∫ x in core g, curveProduct g x) =
    t f*(u f*(q f-bCut f)-area f) := by
  have he : (∫ x in core g, curveProduct g x) =
      ∫ x in core g, (q g-bCut f-exc g x)*t g := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [side a] with x hx h
    have hu := (before a).trans h.1
    rw [curve,hx hu h.2,inverse a b hu h.2,hi a h.1,core_factor a h]
    ring
  rw [he,integral_mul_const,integral_sub (integrable_const _) (exc_int g).integrableOn,
    setIntegral_const,smul_eq_mul,core_length a.term.sel,
    show (∫ x in core g, exc g x) = area f from price_mass a b le_rfl,
    a.u_eq,a.q_eq,a.t_eq,mul_comm]

theorem kappa : Sharp.κ₀ = (t f+bCut f)*(u f*(q f-bCut f)-area f) := by
  let c := a.term.sel
  have hc := curve_int c.alt
  have he : Sharp.κ₀ = ∫ x, curveProduct g x := by
    rw [Sharp.κ₀,← c.score,two_curves c.meas c.alt c.min]
  rw [he,ShellLimit.split hc (edge g),initial_split hc (left_core c).le,
    initial_split hc (before a).le,empty_low a,empty_high a,left_score a b,← core,middle_score a b]
  ring

theorem top_score : H g = bCut f*(u f*(q f-t f-bCut f)-area f) := by
  linarith only [kappa a b,core_score a b,a.term.sel.identity]

#print axioms kappa
#print axioms top_score

end Colouring.Continuum.OneFlat
