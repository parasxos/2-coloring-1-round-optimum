module

public import StrictResidualRaw

@[expose] public section


/-! R09. Evaluate the convex marked contribution at its two endpoints. -/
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


lemma atom {h a b d x : ℝ} (_ha : h<a) (ha' : 0≤a) (hb : 0≤b) (hx : 0≤x) (hx' : x≤d) :
    max (a-h-x) 0*b + max (h-a+x) 0*a ≤ max ((a-h)*b) ((h-a+d)*a) := by
  rcases le_total x (a-h) with he|he
  · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (by linarith only [he]),zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hx) hb).trans (le_max_left _ _)
  rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (by linarith only [he]),zero_mul,zero_add]
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hx' _) ha').trans (le_max_right _ _)

include a hl
lemma face_bound (hα : height g l<α g l) :
    (∫ ξ in Strip.band g, max (α g l-height g l-ri g l ξ) 0)*β g l +
    (∫ ξ in Strip.band g, max (rows g l-u g+ri g l ξ) 0)*α g l ≤
    Large.gap g*max ((α g l-height g l)*β g l)
      ((height g l-α g l+Large.gap g)*α g l) := by
  have hi := (ri_bd a.flat.meas l).int
  have h₁ : Integrable (fun ξ => max (α g l-height g l-ri g l ξ) 0) volume :=
    ((integrable_const _).sub hi).sup (integrable_const _)
  have h₂ : Integrable (fun ξ => max (rows g l-u g+ri g l ξ) 0) volume :=
    ((integrable_const _).add hi).sup (integrable_const _)
  rw [← integral_mul_const,← integral_mul_const,← integral_add (h₁.mul_const _).integrableOn
    (h₂.mul_const _).integrableOn]
  let C := max ((α g l-height g l)*β g l) ((height g l-α g l+Large.gap g)*α g l)
  have hC : Large.gap g*C=∫ _ in Strip.band g, C := by
    rw [setIntegral_const,smul_eq_mul,band_mass a.term.sel]
  rw [hC]
  refine setIntegral_mono_on_ae (((h₁.mul_const _).add (h₂.mul_const _)).integrableOn)
    (integrable_const _) measurableSet_Ioo ?_
  filter_upwards [prior_cap a hl] with ξ hξ h
  rw [show rows g l-u g=height g l-α g l by rw [α,height_id];ring]
  exact atom hα (sub_nonneg.mpr (rows_cap _ (core_le a hl))) (beta_range a hl).1
    (ri_nn g l ξ) (hξ h)

omit a hl in
lemma expand {a b d u h p v x y S:ℝ} (hp : a=u+h-p) (hv : b=u+h-v)
    (hs : S ≤ -u*a*b+(v*(a-h)+x)*b+(p*(b-h-d)+y)*a)
    (hb : x*b+y*a≤d*max ((a-h)*b) ((h-a+d)*a)) :
    S ≤ max ((a-h)*(b-h-d)*(u-a-b)-u*h*(h+d))
      ((a-h)*(b-h)*(u-a-b)-u*h^2-a*d*(u-d)) := by
  rw [show p=u+h-a by linarith only [hp],show v=u+h-b by linarith only [hv]] at hs
  rcases le_total ((a-h)*b) ((h-a+d)*a) with h₀|h₀
  · rw [max_eq_right h₀] at hb
    exact le_trans (by linarith only [hs,hb]) (le_max_right _ _)
  rw [max_eq_left h₀] at hb
  exact le_trans (by linarith only [hs,hb]) (le_max_left _ _)

include b
theorem shell_bound (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hs : 0<shell f g l) :
    let a := α g l
    let b := β g l
    let h := height g l
    let d := Large.gap g
    let u := u g
    shell f g l ≤ max ((a-h)*(b-h-d)*(u-a-b)-u*h*(h+d))
      ((a-h)*(b-h)*(u-a-b)-u*h^2-a*d*(u-d)) := by
  have he := integrated a b hl ha hd hp hs (.inl rfl)
  have hα := active_alpha a b hl ha hd hs
  rw [max_eq_left (numerator a b hl ha hd hp hs).le,raw,firstPrice,
    max_eq_left (sub_nonneg.mpr hα.le)] at he
  exact expand (by rw [α,height_id]) (by rw [β,height_id]) he (face_bound a hl hα)

#print axioms shell_bound


end Colouring.Continuum.Residual
