module

public import StrictOneFlatPins

@[expose] public section


/-! A11. Exact factors of the two curves on each side of the larger cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


include a

lemma before : bRank f < lowerCut g := by
  rw [a.left]
  exact a.active.proj.orient.2

lemma hi (hx : lowerCut g<x) : ZPlateau.a g x = 0 := by
  have he : upperCut g < (x:ℝ) := by rw [a.upper,a.pin,← a.q_eq]; exact hx
  unfold ZPlateau.a tailWidth
  rw [upper_after_cut a.flat.alt he]; exact sub_self _

lemma side : ∀ᵐ x:I, bRank f<x → x<edge g → ZPlateau.b g x = bCut f := by
  filter_upwards [unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (Base.dual a)] with x hx hb he
  have h₀ : bRank f = σ m := by rw [a.top];rfl
  rw [h₀] at hb
  have h₁ := (hx (unitInterval.lt_symm_comm.mp he)).2 (unitInterval.symm_lt_comm.mp hb)
  rw [ZPlateau.b,tailWidth,h₁,a.top]
  rfl

lemma side_before (hx : x<bRank f) : ZPlateau.b g x = 0 := by
  have hu : upperCut (flipOuter g) < (σ x:ℝ) := by
    rw [a.upperDual]
    exact lt_sub_comm.mp (show (x:ℝ)<1-upperCut (flipOuter f) from hx)
  rw [ZPlateau.b,tailWidth,upper_after_cut a.flat.flip.alt hu]
  exact sub_self _

include b
lemma inverse (hb : bRank f<x) (he : x<edge g) : ZPlateau.B g x = t g := by
  have h₀ : bRank f = σ m := by rw [a.top]; rfl
  rw [h₀] at hb
  have h₁ : σ x < m := unitInterval.symm_lt_comm.mp hb
  have h₂ : lowerCut (flipOuter g)<σ x := unitInterval.lt_symm_comm.mp he
  rw [ZPlateau.B,inverseTrace,t,q,← massIio]
  apply measureReal_congr
  filter_upwards [(flat a b).flat',Base.dual a,volume.ae_ne (lowerCut (flipOuter g))]
    with y hy hy' hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact iff_of_true ((hy h).trans_le h₂.le) h
  exact iff_of_false (fun hv => h₁.not_ge ((hy' h).1.trans hv)) h.not_gt

omit b in
lemma core_factor (hx : x∈core g) : A g x = q g-exc g x :=
  eq_sub_of_add_eq (Intermediate.core_exc a.flat.meas a.flat.alt a.flat.opt hx).symm

lemma core_score : j g = t f*(q f*u f-area f) := by
  have he : (∫ x in core g, A g x * ZPlateau.B g x) =
      ∫ x in core g, (q g-exc g x)*t g := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    rw [core_factor a hx,inverse a b ((before a).trans hx.1) hx.2]
  rw [core_j a.term.sel,he,integral_mul_const,
    integral_sub (integrable_const _) (exc_int g).integrableOn,setIntegral_const,smul_eq_mul,
    core_length a.term.sel,show (∫ x in core g, exc g x) = area f from price_mass a b le_rfl,
    a.u_eq,a.q_eq,a.t_eq]
  ring

#print axioms core_score

end Colouring.Continuum.OneFlat
