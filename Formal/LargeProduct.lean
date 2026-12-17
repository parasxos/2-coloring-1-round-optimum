module

public import LargeTotals

@[expose] public section


/-! A12. Factor the two adjacent and the two exterior product positions
in the slice of the collision integral. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

abbrev Slice := Pair → ℝ
variable {A B C : Slice} {a : I}

def plane (a w : I) (A : Slice) := ∫ x in Ioo a w, row a w A x
def solid (a w : I) (F : T → ℝ) :=
  ∫ x in Ioo a w, ∫ y in Ioo a w, ∫ z in Ioo a w, F (x,y,z)

lemma plane_add (ha : Bounded A) (hb : Bounded B) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, A (x,y)+B (x,y)) = plane a w A + plane a w B := by
  rw [plane,plane,← integral_add (row_bd ha _ _).int.integrableOn (row_bd hb _ _).int.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  exact integral_add (ha.comp (measurable_const.prodMk measurable_id)).int.integrableOn
    (hb.comp (measurable_const.prodMk measurable_id)).int.integrableOn

lemma plane_col (ha : Bounded A) (a w : I) :
    plane a w A = ∫ y in Ioo a w, col a w A y :=
  swap (F:=fun x y => A (x,y)) ha a w

lemma link (ha : Bounded A) (hb : Bounded B) (a w : I) :
    solid a w (fun p => A (p.1,p.2.1)*B p.2) =
      ∫ y in Ioo a w, col a w A y * row a w B y := by
  have b : Bounded (fun p : Pair => A p * row a w B p.2) :=
    ha.mul ((row_bd hb _ _).comp measurable_snd)
  unfold solid
  simp_rw [integral_const_mul]
  change (∫ x in Ioo a w, ∫ y in Ioo a w, A (x,y)*row a w B y) = _
  rw [swap (F:=fun x y => A (x,y)*row a w B y) b]
  simp_rw [integral_mul_const]
  rfl

lemma last_link (hg : Measurable g) (hb : Bounded B) (w : I) :
    solid (small g) w (fun p => U g p * B p.2) =
      plane (small g) w (B * backward g w) := by
  let R := Ioo (small g) w
  have hm := (U_bd hg).mul (hb.comp measurable_snd)
  have h : Bounded (fun p : Pair => ∫ z in R, U g (p.1,p.2,z)*B (p.2,z)) :=
    slot_bd (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) _ _
  rw [solid,swap (F:=fun x y => ∫ z in R, U g (x,y,z)*B (y,z)) h]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro y _
  have hx : Bounded (fun p : Pair => U g (p.1,y,p.2)*B (y,p.2)) :=
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  dsimp only [R]
  rw [swap (F:=fun x z => U g (x,y,z)*B (y,z)) hx]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro z _
  dsimp only
  rw [integral_mul_const,mul_comm]
  rfl

lemma first_link (g : Rule) (A : Slice) (w : I) :
    solid (small g) w (fun p => A (p.1,p.2.1)*U g p) =
      plane (small g) w (A * forward g w) := by
  unfold solid
  simp_rw [integral_const_mul]
  rfl

#print axioms link
#print axioms last_link
end Colouring.Continuum.Large
