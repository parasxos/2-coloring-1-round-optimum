module

public import LargePartition

@[expose] public section


/-! A12. Recursion over the location of the largest of three or four independent ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {X : Type} [MeasurableSpace X] {a : I}

def face₂ (a : I) (F : Pair → ℝ) (w : I) :=
  (∫ y in Ioo a w, F (w,y)) + ∫ x in Ioo a w, F (x,w)

def face₃ (a : I) (F : T → ℝ) (w : I) :=
  (∫ y in Ioo a w, ∫ z in Ioo a w, F (w,y,z)) +
    ∫ x in Ioo a w, face₂ a (fun p => F (x,p)) w

def face₄ (a : I) (F : Tree.Quad → ℝ) (w : I) :=
  (∫ y in Ioo a w, ∫ z in Ioo a w, ∫ r in Ioo a w, F (w,y,z,r)) +
    ∫ x in Ioo a w, face₃ a (fun p => F (x,p)) w

lemma bd₂ {F : X → Pair → ℝ} (h : Bounded (Function.uncurry F))
    {v : X → I} (hv : Measurable v) (a : I) : Bounded (fun x => face₂ a (F x) (v x)) :=
  (under (h.comp (measurable_fst.prodMk ((hv.comp measurable_fst).prodMk measurable_snd))) a hv).add
    (under (h.comp (measurable_fst.prodMk (measurable_snd.prodMk (hv.comp measurable_fst)))) a hv)

lemma bd₃ {F : X → T → ℝ} (h : Bounded (Function.uncurry F))
    {v : X → I} (hv : Measurable v) (a : I) : Bounded (fun x => face₃ a (F x) (v x)) := by
  have b : Bounded (fun p : (X × I) × I => F p.1.1 (v p.1.1,p.1.2,p.2)) :=
    h.comp (show Measurable (fun p : (X × I) × I => (p.1.1,v p.1.1,p.1.2,p.2)) by fun_prop)
  have c := bd₂ (F:=fun p : X × I => fun q => F p.1 (p.2,q))
    (h.comp (show Measurable (fun p : (X × I) × Pair => (p.1.1,p.1.2,p.2)) by fun_prop))
    (hv.comp measurable_fst) a
  exact (under (under b a (hv.comp measurable_fst)) a hv).add (under c a hv)

lemma sum₂ {F : Pair → ℝ} (hf : Bounded F) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, F (x,y)) = ∫ y in Ioo a w, face₂ a F y :=
  triangles (F:=fun x y => F (x,y)) hf a w

lemma sum₃ {F : T → ℝ} (hf : Bounded F) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, ∫ z in Ioo a w, F (x,y,z)) =
      ∫ y in Ioo a w, face₃ a F y := by
  let G := fun x z => face₂ a (fun p => F (x,p)) z
  have b : Bounded (Function.uncurry G) :=
    bd₂ (F:=fun p : Pair => fun q => F (p.1,q))
      (hf.comp (show Measurable (fun p : Pair × Pair => (p.1.1,p.2)) by fun_prop)) measurable_snd a
  have he (x w : I) : (∫ y in Ioo a w, ∫ z in Ioo a w, F (x,y,z)) = ∫ z in Ioo a w, G x z :=
    sum₂ (F:=fun q => F (x,q)) (hf.comp (measurable_const.prodMk measurable_id)) a w
  simp_rw [he,triangles b a w,face₃,he] <;> rfl

lemma sum₄ {F : Tree.Quad → ℝ} (hf : Bounded F) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, ∫ z in Ioo a w, ∫ r in Ioo a w, F (x,y,z,r)) =
      ∫ y in Ioo a w, face₄ a F y := by
  let G := fun x z => face₃ a (fun p => F (x,p)) z
  have b : Bounded (Function.uncurry G) :=
    bd₃ (F:=fun p : Pair => fun q => F (p.1,q))
      (hf.comp (show Measurable (fun p : Pair × T => (p.1.1,p.2)) by fun_prop)) measurable_snd a
  have he (x w : I) : (∫ y in Ioo a w, ∫ z in Ioo a w, ∫ r in Ioo a w, F (x,y,z,r)) =
      ∫ z in Ioo a w, G x z :=
    sum₃ (F:=fun q => F (x,q)) (hf.comp (measurable_const.prodMk measurable_id)) a w
  simp_rw [he,triangles b a w,face₄,he] <;> rfl

#print axioms sum₃
#print axioms sum₄
end Colouring.Continuum.Large
