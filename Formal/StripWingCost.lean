module

public import StripOmit

@[expose] public section


/-! A07. Cost on a central column and its two external row sections. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

lemma posI (r : Pair) : 0 ≤ a.I₀ r := by
  rcases a.bl.bit r with h|h <;> simp [I₀,h]

lemma earlyCost (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (d : a.Ready g l) :
    ∀ᵐ y, y∈J g l → (∫ z in J g l, a.lCost g h l (y,z)) ≤
      ((l:ℝ)-t g)*(∫ z in J g l, a.I₀ (y,z)) ∧
    (∫ ξ in band g, a.lCost g h l (y,ξ)) ≤
      -(∫ ξ in band g, a.I₀ (y,ξ)*(t g-l-μ g ξ)) := by
  have he := (b.out_price c).and (b.out_cap c)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,d.colC] with y hy hc hY
  have hl := hc (Or.inl hY)
  have hi : Bounded (fun z => a.I₀ (y,z)) := a.Ib.comp (measurable_const.prodMk measurable_id)
  have hb : Bounded (fun z => a.lCost g h l (y,z)) :=
    (a.lb b.meas g l).comp (measurable_const.prodMk measurable_id)
  constructor
  · rw [← integral_const_mul]
    refine setIntegral_mono_on_ae hb.int.integrableOn (hi.int.const_mul _).integrableOn (jm g l) ?_
    filter_upwards [hy] with z hz hZ
    have hw := hz.2 ((Layer.less_cut c).trans hZ.1)
    unfold lCost
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hw hl) (a.posI (y,z))]
  have hi' : Bounded (fun ξ => t g-l-μ g ξ) := (Bounded.const _).sub (exc_bd _)
  rw [← integral_neg]
  refine setIntegral_mono_on_ae hb.int.integrableOn (hi.mul hi').int.neg.integrableOn (bm g) ?_
  filter_upwards [hy] with ξ hξ _
  unfold lCost
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hξ.1 hl) (a.posI (y,ξ))]

lemma centerCost (d : a.Ready g l) :
    ∀ᵐ y, y∈J g l → (∫ z in J g l, a.cCost g l (z,y)) ≤
      (∫ z in J g l, a.center (z,y))*
        (-(1-2*q g)+(∫ z in J g l, a.I₀ (y,z))-(∫ ξ in band g, a.left (y,ξ))) := by
  filter_upwards [d.oldL] with y hy hY
  have hc : Bounded (fun z => a.center (z,y)) := a.bc.bd.comp (measurable_id.prodMk measurable_const)
  have he : Bounded (fun z => a.cCost g l (z,y)) :=
    (a.cb g l).comp (measurable_id.prodMk measurable_const)
  rw [← integral_mul_const]
  refine setIntegral_mono_on_ae he.int.integrableOn (hc.int.mul_const _).integrableOn (jm g l) ?_
  filter_upwards [d.colR] with z hz hZ
  refine mul_le_mul_of_nonneg_left ?_ (by rcases a.bc.bit (z,y) with e|e <;> simp [e])
  linarith only [hy hY,hz hZ]

lemma i_part (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (d : a.Ready g l) :
    ∀ᵐ y, y∈J g l →
      (∫ z in J g l, a.cCost g l (z,y)) + (∫ z in J g l, a.lCost g h l (y,z)) +
      (∫ ξ in band g, a.lCost g h l (y,ξ)) ≤ a.iPart g l y-a.oPart g l y := by
  filter_upwards [a.earlyCost c b d,a.centerCost d] with y hl hc hY
  have hi : Bounded (fun z => a.center (z,y)) := a.bc.bd.comp (measurable_id.prodMk measurable_const)
  have hu : a.oPart g l y = (∫ z in J g l, a.center (z,y))*(1-2*q g)+
      (∫ z in J g l, a.center (z,y)*Z g z) := by
    unfold oPart mid
    simp_rw [mul_add]
    erw [integral_add (hi.int.mul_const _).integrableOn (hi.mul (Z_bd g)).int.integrableOn,
      integral_mul_const]
  rw [iPart,integral_mul_const,hu]
  have hx := congrArg (·*(∫ z in J g l, a.I₀ (y,z))) (a.rCol c b y)
  rw [L_eq] at hx
  linarith only [hx,hc hY,(hl hY).1,(hl hY).2,a.price_zero c b y]

#print axioms i_part
end Marker
end Colouring.Continuum.Strip
