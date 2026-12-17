module

public import LargeFaces
public import SharpLargeCost

@[expose] public section


/-! A12. The two exact integrals whose difference is the directed score. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {a : I}

def UU (g : Rule) (p : Tree.Quad) := U g (Tree.left p)*U g p.2
lemma UU_bd (hg : Measurable g) : Bounded (UU g) :=
  ((U_bd hg).comp Tree.left_meas).mul ((U_bd hg).comp measurable_snd)

lemma int₃ {F : T → ℝ} (hf : Bounded F) (R : Set I) :
    (∫ p in R ×ˢ R ×ˢ R, F p) = ∫ x in R, ∫ y in R, ∫ z in R, F (x,y,z) := by
  rw [Measure.volume_eq_prod (α:=I) (β:=Pair),setIntegral_prod _ hf.int.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  have hh : Bounded (fun p : Pair => F (x,p)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ hh.int.integrableOn]

lemma int₄ {F : Tree.Quad → ℝ} (hf : Bounded F) (R : Set I) :
    (∫ p in R ×ˢ R ×ˢ R ×ˢ R, F p) = ∫ x in R, ∫ y in R, ∫ z in R, ∫ w in R, F (x,y,z,w) := by
  rw [Measure.volume_eq_prod (α:=I) (β:=T),setIntegral_prod _ hf.int.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  exact int₃ (F:=fun p => F (x,p)) (hf.comp (measurable_const.prodMk measurable_id)) R

lemma inv_bits (g : Rule) : U g = (event g)ᶜ.indicator 1 := by
  funext v
  by_cases hv : v ∈ event g <;> simp [U,bits,indicator,hv]

lemma inv_pair (g : Rule) : UU g = (both (event g)ᶜ).indicator 1 := by
  funext v
  unfold UU
  rw [inv_bits]
  by_cases h : Tree.left v ∈ (event g)ᶜ <;> by_cases k : v.2 ∈ (event g)ᶜ <;>
    simp only [both,mem_inter_iff,mem_preimage,indicator,Pi.one_apply,h,k] <;> simp_all

lemma total_M (hg : Measurable g) (w : I) :
    M (piece g g w) = ∫ z in Ioo (small g) w, face₃ (small g) (U g) z := by
  let R := Ioo (small g) w
  rw [← sum₃ (U_bd hg),← int₃ (U_bd hg) R,inv_bits,
    integral_indicator_one (event_meas hg).compl,measureReal_def,
    Measure.restrict_apply (event_meas hg).compl]
  rfl

lemma total_J (hg : Measurable g) (w : I) :
    Tree.J (piece g g w) = ∫ z in Ioo (small g) w, face₄ (small g) (UU g) z := by
  let R := Ioo (small g) w
  have he : both (piece g g w) = both (event g)ᶜ ∩ (R ×ˢ R ×ˢ R ×ˢ R) := by
    ext v
    simp only [both,piece,Tree.left,mem_inter_iff,mem_preimage,mem_prod,R,small]
    tauto
  rw [← sum₄ (UU_bd hg),← int₄ (UU_bd hg) R,inv_pair,
    integral_indicator_one (both_meas (event_meas hg).compl),measureReal_def,
    Measure.restrict_apply (both_meas (event_meas hg).compl),Tree.J,he]
  rfl

lemma bd₄ {F : Tree.Quad → ℝ} (hf : Bounded F) (a : I) : Bounded (face₄ a F) := by
  have b : Bounded (fun p : ((I × I) × I) × I => F (p.1.1.1,p.1.1.2,p.1.2,p.2)) :=
    hf.comp (show Measurable (fun p : ((I × I) × I) × I => (p.1.1.1,p.1.1.2,p.1.2,p.2)) by fun_prop)
  have c := bd₃ (F:=fun p : Pair => fun q => F (p.2,q))
    (hf.comp (show Measurable (fun p : Pair × T => (p.1.2,p.2)) by fun_prop)) measurable_fst a
  exact (under (under (under b a measurable_fst.fst) a measurable_fst) a measurable_id).add
    (under c a measurable_id)

#print axioms total_M
#print axioms total_J
end Colouring.Continuum.Large
