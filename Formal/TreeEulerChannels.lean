module

public import TreeEulerResponse

@[expose] public section


/-! R10. A common intermediate rank in the two interface decisions
gives the joint column. Its remaining term is the band cube. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {g h : Rule} {l : I}

def mixed (g h : Rule) (l : I) (v : Pair) :=
  ∫ i in Strip.J g l, (height g l+Large.gap g-incoming g h l (i,v.1))*W h i v.1 v.2

def cube (g h : Rule) (l : I) (v : Pair) :=
  3*(height g l+Large.gap g)*inX g h v - 3*outX g h v*incoming g h l v -
    4*outX g h v*inX g h v

lemma mixed_bd (g : Rule) (l : I) (hh : Measurable h) : Bounded (mixed g h l) :=
  slot_bd (((Bounded.const _).sub ((incoming_bd g l hh).comp
      (measurable_snd.prodMk measurable_fst.fst))).mul ((Collapse.bbits hh).comp measurable_swap)) _ _

lemma cube_bd (g : Rule) (l : I) (hh : Measurable h) : Bounded (cube g h l) :=
  (((Bounded.const _).mul (inX_bd g hh)).sub (((Bounded.const 3).mul (outX_bd g hh)).mul
    (incoming_bd g l hh))).sub (((Bounded.const 4).mul (outX_bd g hh)).mul (inX_bd g hh))

lemma shifted_mixed (g : Rule) (l : I) (hh : Measurable h) :
    (∫ v in Strip.J g l ×ˢ Strip.J g l, firstTerm g h l v) =
      ∫ v in Strip.J g l ×ˢ Strip.band g, mixed g h l v := by
  let c := height g l+Large.gap g
  have he (v:Pair) : firstTerm g h l v =
      ∫ z in Strip.band g, (c-incoming g h l v)*W h v.1 v.2 z := by
    rw [integral_const_mul,firstTerm,← height_gap]
    rfl
  rw [Measure.volume_eq_prod,setIntegral_prod _ (firstTerm_bd g l hh).int.integrableOn,
    setIntegral_prod _ (mixed_bd g l hh).int.integrableOn]
  simp_rw [he]
  have hi : Bounded (fun v:Pair => ∫ z in Strip.band g, (c-incoming g h l v)*W h v.1 v.2 z) :=
    (funext he : firstTerm g h l = _ ) ▸ firstTerm_bd g l hh
  refine Eq.trans (integral_integral_swap (f:=fun i y =>
    ∫ z in Strip.band g, (c-incoming g h l (i,y))*W h i y z) ?_) ?_
  · rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi.int.integrableOn
  apply integral_congr_ae
  filter_upwards with y
  refine integral_integral_swap (f:=fun i z =>
    (c-incoming g h l (i,y))*W h i y z) ?_
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact (((Bounded.const c).sub ((incoming_bd g l hh).comp
    (measurable_fst.prodMk measurable_const))).mul ((Collapse.bbits hh).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).int.integrableOn

lemma channels (g : Rule) (l : I) (hh : Measurable h) :
    interface g h l =
      (∫ v in Strip.J g l ×ˢ Strip.band g, column g h l v) +
      (∫ v in Strip.band g ×ˢ Strip.band g, cube g h l v) := by
  let c := height g l+Large.gap g
  have he (v : Pair) : column g h l v = mixed g h l v + secondTerm g h l v +
      (2*c)*outX g h v := by
    unfold column mixed secondTerm c
    ring
  have hf (v : Pair) : thirdTerm g h l v = 2*c*incoming g h l v + cube g h l v := by
    unfold thirdTerm cube c
    rw [height_gap]
    ring
  have hw : (∫ v in Strip.band g ×ˢ Strip.band g, incoming g h l v) =
      ∫ v in Strip.J g l ×ˢ Strip.band g, outX g h v :=
    boxes hh measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
  rw [interface,shifted_mixed g l hh]
  simp_rw [he,hf]
  have hi := (mixed_bd g l hh).add (secondTerm_bd g l hh)
  erw [integral_add hi.int.integrableOn ((outX_bd g hh).int.const_mul _).integrableOn,
    integral_add (mixed_bd g l hh).int.integrableOn (secondTerm_bd g l hh).int.integrableOn,
    integral_add ((incoming_bd g l hh).int.const_mul _).integrableOn (cube_bd g l hh).int.integrableOn,
    integral_const_mul,integral_const_mul,hw]
  ring

#print axioms channels
end Colouring.Continuum.Residual.Mark
