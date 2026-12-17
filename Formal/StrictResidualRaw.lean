module

public import StrictResidualIntegral

@[expose] public section


/-! R09. The capped estimate forces a positive right numerator and both cut inequalities. -/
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


def shell (f g : Rule) (l:I) := trace g l-baseline f g (σ l)

include a b hl
lemma numerator (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hs : 0<shell f g l) : 0<raw g l := by
  have he := integrated a b hl ha hd hp hs (.inr rfl)
  have hh : 0<height g l := sub_pos.mpr hl
  have hα := active_alpha a b hl ha hd hs
  by_contra! h
  rw [max_eq_left (sub_nonneg.mpr hα.le),max_eq_right h,zero_mul,add_zero] at he
  unfold shell at hs
  linarith only [he,hs,mul_nonneg (mul_pos (upos a.term.sel) hh).le (beta_range a hl).1]

omit b in
lemma premium_le (hd : Large.gap g ≤ u g) (hp : 0<rows g l) :
    raw g l ≤ rows g l*(β g l-height g l) := by
  let V := fun ξ:I => max (rows g l-u g+ri g l ξ) 0
  have hi : Integrable V volume :=
    ((integrable_const _).add (ri_bd a.flat.meas l).int).sup (integrable_const _)
  have he : (∫ ξ in Strip.band g, V ξ) ≤ ∫ _ in Strip.band g, rows g l := by
    refine setIntegral_mono_on_ae hi.integrableOn (integrable_const _) measurableSet_Ioo ?_
    filter_upwards [prior_cap a hl] with ξ hξ h
    exact max_le (by linarith only [hξ h,hd]) hp.le
  rw [setIntegral_const,smul_eq_mul,band_mass a.term.sel] at he
  unfold V at he
  unfold raw Large.gap
  linarith only [he]

lemma beta_gt (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hs : 0<shell f g l) : height g l<β g l :=
  sub_pos.mp (pos_of_mul_pos_right
    ((numerator a b hl ha hd hp hs).trans_le (premium_le a hl hd hp)) hp.le)

lemma longer (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hs : 0<shell f g l) (hα : height g l+Large.gap g≤α g l) :
    height g l+Large.gap g<β g l := by
  rw [α,height_id] at hα
  have he := numerator a b hl ha hd hp hs
  have hz : (∫ ξ in Strip.band g, max (rows g l-u g+ri g l ξ) 0) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [prior_cap a hl] with ξ hξ h
    exact max_eq_right (by linarith only [hα,hξ h])
  rw [raw,hz,add_zero] at he
  linarith only [pos_of_mul_pos_right he hp.le]

#print axioms numerator
#print axioms longer


end Colouring.Continuum.Residual
