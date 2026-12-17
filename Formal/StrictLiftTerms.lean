module

public import StrictLiftQuad

@[expose] public section


/-! W11–W18. The three placements of a double hit in the mean. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

open Colouring.Tree (weight)
open Collapse (bbits)
open Hessian (m₁ avg)

def two (f:Rule) (p:Pair) := N f p.1 p.2+D f p.1 p.2+center f p
lemma two_bd (hf:Measurable f) : Bounded (two f) :=
  ((Hessian.N_bd hf).add (Hessian.D_bd hf)).add (center_bd hf)
lemma kernel_bd (hf:Measurable f) (r:I) : Bounded (kernel f r) := by
  rw [funext (kernel_eq hf r)]
  exact (Hessian.F₂_bd hf).sub ((Bounded.const _).mul (two_bd hf))

lemma last_pair (hf:Measurable f) (hp:Bounded V) :
    (∫ p:T,V p.2*bits f p)=∫ z:Pair,V z*N f z.1 z.2 := by
  have hh:= (hp.comp measurable_snd).mul (bbits hf)
  erw [Measure.volume_eq_prod (α:=I) (β:=Pair),integral_prod_symm _ hh.int]
  simp only [integral_const_mul,Collapse.int_in hf]
  rfl

lemma first_pair (hf:Measurable f) (hp:Bounded V) :
    (∫ p:T,V (p.1,p.2.1)*bits f p)=∫ z:Pair,V z*D f z.1 z.2 := by
  have hh:= (hp.comp (measurable_fst.prodMk measurable_snd.fst)).mul (bbits hf)
  have he:=triple_last (S:=univ) (T₁:=univ) hh MeasurableSet.univ
  simp only [univ_prod_univ,Measure.restrict_univ,integral_const_mul,Collapse.int_out hf] at he
  exact he

lemma center_pair (hf:Measurable f) (hp:Bounded V) :
    (∫ p:T,V (p.1,p.2.2)*bits f p)=∫ z:Pair,V z*center f z := by
  let G:=fun p:T=>V (p.1,p.2.2)*bits f p
  have hh:Bounded G:= (hp.comp (measurable_fst.prodMk measurable_snd.snd)).mul (bbits hf)
  change (∫ p,G p)=_
  rw [←centerFirst.map_eq,integral_map centerFirst.aemeasurable hh.meas.aestronglyMeasurable]
  erw [Measure.volume_eq_prod (α:=I) (β:=Pair),integral_prod_symm _
    (centerFirst.integrable_comp_of_integrable hh.int)]
  simp only [Function.comp_apply,G,integral_const_mul]
  rfl

#print axioms first_pair
#print axioms center_pair

end Colouring.Continuum.Residual.Arms.Lift
