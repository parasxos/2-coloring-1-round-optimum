module

public import SharpSupportDirections

@[expose] public section


/-! W03. Integrating a centered direction in each exterior slot. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}


def weights (b:I→ℝ) (s d:ℝ) (p:Pair) :=
  b p.1*b p.2+s*(b p.1+b p.2)+d

lemma weights_bd (hb:Bounded b) (s d:ℝ) : Bounded (weights b s d) :=
  (((hb.comp measurable_fst).mul (hb.comp measurable_snd)).add
    ((Bounded.const _).mul ((hb.comp measurable_fst).add
      (hb.comp measurable_snd)))).add (Bounded.const _)

lemma affine_center {F:I→ℝ} (hb:Bounded b) (he:(∫x,b x)=0) (hf:Bounded F)
    (a d C D:ℝ) :
    (∫ x, a*(b x*F x)+d*F x+C*b x+D) =
      a*(∫ x,b x*F x)+d*(∫ x,F x)+D := by
  have ha := (hb.mul hf).int.const_mul a
  have hd := hf.int.const_mul d
  have hc := hb.int.const_mul C
  erw [integral_add ((ha.add hd).add hc) (integrable_const _),
    integral_add (ha.add hd) hc,integral_add ha hd,integral_const_mul,
    integral_const_mul,integral_const_mul,he,mul_zero,add_zero,integral_const,
    probReal_univ,one_smul]

lemma exterior_pair {F G:I→ℝ} (hb:Bounded b) (he:(∫x,b x)=0)
    (hf:Bounded F) (hg:Bounded G) (s d C:ℝ) :
    (∫ v:Pair,weights b s d v*(F v.1*G v.2-C)) =
      (∫ x,b x*F x)*(∫ y,b y*G y)+
      s*((∫ x,b x*F x)*(∫ y,G y)+(∫ x,F x)*(∫ y,b y*G y))+
      d*((∫ x,F x)*(∫ y,G y)-C) := by
  have hint := (weights_bd hb s d).mul (((hf.comp measurable_fst).mul
    (hg.comp measurable_snd)).sub (Bounded.const C))
  rw [Measure.volume_eq_prod,integral_prod _ hint.int]
  let J := ∫ y,b y*G y
  let L := ∫ y,G y
  refine Eq.trans ?_ ((affine_center hb he hf (J+s*L) (s*J+d*L) (-s*C) (-d*C)).trans
    (by unfold J L;ring))
  apply integral_congr_ae
  filter_upwards with x
  refine Eq.trans ?_ ((affine_center hb he hg ((b x+s)*F x) ((s*b x+d)*F x)
    (-(b x+s)*C) (-(s*b x+d)*C)).trans (by dsimp only [J,L];ring))
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [weights]
  ring

def quad_turn : Pair × Pair → Tree.Quad := fun v => (v.2.1,v.1.1,v.1.2,v.2.2)

lemma quad_turn_mp : MeasurePreserving quad_turn volume volume := by
  have h : MeasurePreserving (fun v:Pair × Pair => (v.1.1,v.1.2,v.2.1,v.2.2)) volume volume :=
    volume_preserving_prodAssoc
  have e : MeasurePreserving (fun x:Tree.Quad => (x.1,x.2.1,x.2.2.2,x.2.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)
  exact Tree.rot_pres.comp (e.comp h)

def poly (b:I→ℝ) (p:Tree.Quad) :=
  weights b (b p.2.1+b p.2.2.1) (b p.2.1*b p.2.2.1) (p.1,p.2.2.2)

lemma poly_bd (hb:Bounded b) : Bounded (poly b) := by
  have a : Bounded (fun p:Tree.Quad => b p.1) := hb.comp measurable_fst
  have c : Bounded (fun p:Tree.Quad => b p.2.1) := hb.comp measurable_snd.fst
  have d : Bounded (fun p:Tree.Quad => b p.2.2.1) := hb.comp measurable_snd.snd.fst
  have e : Bounded (fun p:Tree.Quad => b p.2.2.2) := hb.comp measurable_snd.snd.snd
  exact ((a.mul e).add ((c.add d).mul (a.add e))).add (c.mul d)

lemma quadratic_slots (hh:Measurable h) (hb:Bounded b) :
    Tree.quadratic 1 (event h) b = ∫ v:Pair, ∫ p:Pair,
      weights b (b v.1+b v.2) (b v.1*b v.2) p*
        ((1-W h p.1 v.1 v.2)*W h v.1 v.2 p.2-value h) := by
  let U := fun p:Tree.Quad => poly b p*Hessian.raw h p.1 p.2.1 p.2.2.1 p.2.2.2
  have hi : Bounded U := (poly_bd hb).mul (Hessian.raw_bd hh)
  have he : Tree.quadratic 1 (event h) b=∫ p,U p := by
    have hm := integral_map Tree.order4_pres.aemeasurable hi.meas.aestronglyMeasurable
    rw [Tree.order4_pres.map_eq] at hm
    refine Eq.trans ?_ hm.symm
    apply integral_congr_ae
    filter_upwards with x
    have hu : poly b (Tree.order4 x) = Tree.twoSlots b x := by
      change b (x 0)*b (x 3)+(b (x 1)+b (x 2))*(b (x 0)+b (x 3))+b (x 1)*b (x 2) = _
      unfold Tree.twoSlots
      ring
    rw [Tree.field,←raw_pay,←hu]
  have hv := hi.comp quad_turn_mp.measurable
  have hm := integral_map quad_turn_mp.aemeasurable hi.meas.aestronglyMeasurable
  rw [quad_turn_mp.map_eq] at hm
  erw [he,hm,Measure.volume_eq_prod,integral_prod _ hv.int]
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [U,quad_turn,Hessian.raw,poly,Function.comp_apply]
  ring

#print axioms quadratic_slots
#print axioms exterior_pair
end Colouring.Continuum.Residual.Arms
