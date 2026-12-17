module

public import StrictMatchActual
public import TreeMatchLimit

@[expose] public section


/-! K05. Price on a truncated cube via the actual shell, a polynomial primitive and the matched restriction. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

lemma price_prim_int (g:Rule) (r:I) : Integrable (basePrice g r) volume :=
  (show Continuous (basePrice g r) from by unfold basePrice;fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma interval_actual (hg:Measurable g) (r:I) (w:I) :
    priceAt (rev g) (Ioo (endT g) w) (1+(r:ℝ)-2*t g) =
      ∫ y in Ioo (endT g) w,facePrice g r y := by
  have he:event (rev g)=(event g)ᶜ := by ext x; simp [event,rev]
  rw [price_eq (rev_meas hg) measurableSet_Ioo,he]
  change _*Tree.M (piece g g w)-Tree.J (piece g g w)=_
  have h : (∫ y in Ioo (endT g) w,facePrice g r y) =
      score g g w+(r:ℝ)*Tree.M (piece g g w) := by
    rw [score_integral hg,total_M hg,←integral_const_mul,
      ←integral_add (actual_int hg).integrableOn ((three_bd hg).int.const_mul _).integrableOn]
    rfl
  rw [h,score]
  ring

variable (a:Source g r)
include a
lemma price_prim (h:i≤j) : (∫ x in Ioo i j, basePrice g r x) = prim g r j - prim g r i := by
  let G := fun x : ℝ => (1+(r:ℝ)-2*t g)*(x-t g)^2 -
    (x-cEdge g r)*((q g-t g)*(x-q g)-WeightedLayer.total g)
  refine interval_primitive (G:=G) (F:=prim g r) ?_ (by unfold G; fun_prop) h
  intro x
  have ht := (hasDerivAt_id' x).sub_const (t g)
  have he := (hasDerivAt_id' x).sub_const (cEdge g r:ℝ)
  convert ((((ht.pow 3).const_mul (coreK g r+coreD g)).div_const 3).sub
    (((he.pow 3).const_mul (q g-t g)).div_const 3)).sub
      (((he.pow 2).const_mul ((q g-t g)*coreK g r-WeightedLayer.total g)).div_const 2) using 1
  · funext y
    simp [prim,coreD,a.edge]
  simp only [G,coreK,coreD,a.edge]
  ring

lemma interval_total (h:cEdge g r≤w) :
    priceAt (rev g) (Ioo (endT g) w) (1+(r:ℝ)-2*t g) =
      priceAt (rev g) (Ioo (endT g) (cEdge g r)) (1+(r:ℝ)-2*t g) +
      (prim g r w-prim g r (1+(r:ℝ)-t g)) +
        ∫ x in Ioo (cEdge g r) w, (facePrice g r x-basePrice g r x) := by
  have hg:=a.pins.state.meas
  rw [interval_actual hg,interval_actual hg,
    split_interval (face_integrable hg r) (a.pins.order.trans a.qedge).le h,
    integral_sub (face_integrable hg r).integrableOn (price_prim_int g r).integrableOn,
    price_prim a h,a.edge]
  ring

lemma interval_scale (d:Selected f) :
    priceAt (rev g) (Ioo (endT g) (cEdge g r)) (1+(r:ℝ)-2*t g) ≤
      (3+Sharp.κ₀)/8*(coreK g r+coreD g)^4 := by
  let S:=Ioo (endT g) (cEdge g r)
  have he : (volume.restrict S).real univ = 1+(r:ℝ)-2*t g := by
    rw [measureReal_restrict_apply_univ,massIoo (a.pins.order.trans a.qedge).le,a.edge]
    unfold t q;ring
  have hh:=Insert.upper d (rev_meas a.pins.state.meas) (volume.restrict S)
  rw [he,Insert.price,Measure.prod_restrict,←Measure.volume_eq_prod] at hh
  rw [kgap_id r] at hh ⊢
  exact hh

#print axioms interval_scale
#print axioms interval_total

end Colouring.Continuum.Residual.Arms.Step


