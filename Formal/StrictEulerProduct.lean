module

public import StrictEulerRanges

@[expose] public section


/-! R10. A product estimate for the signed errors, with the overlap charged only once. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


abbrev i₀ (g:Rule) (l:I) := α g l-height g l
abbrev j₀ (g:Rule) (l:I) := β g l-height g l-Large.gap g

include a b c
theorem product :
    K₀ g l*(i₀ g l*A₀ g l-paidL g l) + (K₀ g l*j₀ g l-A₀ g l)*B₀ g l ≤
    K₀ g l^2*E g l + K₀ g l*paidR g l := by
  let V := fun x => β g l-M g l x
  let P := fun x => (M g l x-height g l-Large.gap g)*rightCost g l x
  let R := rightCost g l
  let K := K₀ g l
  let B := K*j₀ g l-A₀ g l
  let μ:= volume.restrict (rightSet g l)
  have hv : Integrable V μ := ((Bounded.const _).sub (M_bd a.flat.meas l)).int.integrableOn
  have hp : Integrable P μ := ((((M_bd a.flat.meas l).sub (Bounded.const _)).sub
    (Bounded.const _)).mul (right_bd a.flat.meas l)).int.integrableOn
  have hr : Integrable R μ := (right_bd a.flat.meas l).int.integrableOn
  have hi : Integrable (overlap g l) μ := (joint_int a).integral_prod_left
  have he : (∫ x in rightSet g l,K*overlap g l x+B*R x) ≤
      ∫ x in rightSet g l,K^2*V x+K*P x := by
    refine setIntegral_mono_on_ae ((hi.const_mul _).add (hr.const_mul _))
      ((hv.const_mul _).add (hp.const_mul _)) (H_meas _ _ _) ?_
    filter_upwards [right_range a b c] with x hx hy
    obtain ⟨hl,hu⟩ := overlap_le a b c hy
    dsimp only [K,B,R,V,P,j₀]
    linarith only [mul_le_mul_of_nonneg_left hl (hx hy).1,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hx hy).2)]
  rw [integral_add (hi.const_mul _) (hr.const_mul _),integral_add (hv.const_mul _) (hp.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    joint a c,show (∫ x in rightSet g l,V x)=E g l from right_slack a c] at he
  exact he

omit a b c in
lemma budget_scalar {W u h z α β A B K i j:ℝ} (hh:0 < h) (hz:0≤z) (hi:0 < i) (hj:0 < j)
    (hk:0 < K) (hi':i=α-h) (hj':j=β-h-z) (hk':K=u+h-α-j)
    (ha:A≤β*K) (hb:B≤α*K) (hb':0≤B)
    (hw:W≤ i*j*(u-α-β)-u*h*(h+z))
    (he:K*i*A+(K*j-A)*B≤K*W) : i*A≤W := by
  rcases le_total A (K*j) with e|e
  · apply le_of_mul_le_mul_left _ hk
    linarith only [he,mul_nonneg (sub_nonneg.mpr e) hb']
  have hp : K*(i*j-h*(h+z))≤W := by
    apply le_of_mul_le_mul_left _ hk
    rw [show α=i+h by linarith only [hi']] at hb
    rw [show β=j+h+z by linarith only [hj']] at ha
    linarith only [he,mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr e),
      mul_le_mul_of_nonneg_right ha (mul_nonneg hh.le hk.le)]
  have he' : K*(i*j-h*(h+z))>i*j*(u-α-β)-u*h*(h+z) := by
    rw [show K=u-i-j by linarith only [hk',hi'],show α=i+h by linarith only [hi'],
      show β=j+h+z by linarith only [hj']]
    linarith only [mul_pos (mul_pos hi hj) (show 0 < 2*h+z by linarith),
      mul_nonneg (mul_pos hh (add_pos_of_pos_of_nonneg hh hz)).le (add_pos hi hj).le]
  exact (he'.not_ge (hp.trans hw)).elim

#print axioms product
#print axioms budget_scalar


end Colouring.Continuum.Residual.Arms
