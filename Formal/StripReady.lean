module

public import StripBoundary

@[expose] public section


/-! Local estimates used for a marker taken on the residual side. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

structure Ready (a : Marker) (g : Rule) (l : I) : Prop where
  colC : ∀ᵐ y, y∈zone g l → Stripe.col (a.single g l).center y ≤ l
  colR : ∀ᵐ y, y∈J g l → 1-q g ≤ Stripe.col (a.single g l).right y
  oldC : ∀ᵐ y, y∈J g l → Stripe.row a.center y ≤
    (l:ℝ)+(∫ z in J g l, a.center (y,z))+(∫ ξ in band g, a.center (y,ξ))
  oldL : ∀ᵐ y, y∈J g l →
    1-q g-(∫ z in J g l, a.I₀ (y,z))+(∫ ξ in band g, a.left (y,ξ)) ≤ Stripe.row a.left y
  bandL : ∀ᵐ ξ, ξ∈band g → 1-t g+μ g ξ-a.w g ξ ≤ Stripe.row a.left ξ

def kPart (a : Marker) (g : Rule) (l : I) (y : I) :=
  ∫ z in J g l, a.K₀ (z,y)*(last g (a.w g) z-row (lowerCut g) (σ l) a.O y)
def iPart (a : Marker) (g : Rule) (l : I) (y : I) :=
  ∫ z in J g l, a.I₀ (y,z)*(u g-col (lowerCut g) (σ l) a.O y)
def oPart (a : Marker) (g : Rule) (l : I) (y : I) :=
  ∫ z in J g l, a.center (z,y)*mid g z

lemma wb (g : Rule) : Bounded (a.w g) := row_bd a.Ib _ _
lemma wrange (c : Selected g) (y : I) : a.w g y ∈ Icc 0 (q g-t g) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioo (fun z _ => ?_),?_⟩
  · rcases a.bl.bit (y,z) with he|he <;> simp [I₀,he]
  have e : a.w g y ≤ ∫ _ in band g, (1:ℝ) := by
    refine setIntegral_mono_on (a.Ib.comp (measurable_const.prodMk measurable_id)).int.integrableOn
      (integrable_const _).integrableOn measurableSet_Ioo ?_
    intro z _
    rcases a.bl.bit (y,z) with he|he <;> simp [I₀,he]
  rwa [setIntegral_const,smul_eq_mul,band_mass c,mul_one] at e

lemma rRow (c : Endpoint f g e X s m) (b : Prefix f g h l p) (x : I) :
    (∫ y in J g l, a.center (x,y)) = L g l-row (lowerCut g) (σ l) a.O x := by
  unfold row O
  erw [integral_sub (integrable_const _)
    (a.bc.bd.comp (measurable_const.prodMk measurable_id)).int.integrableOn,
    setIntegral_const,smul_eq_mul,j_mass c b,mul_one,sub_sub_cancel]; rfl

lemma rCol (c : Endpoint f g e X s m) (b : Prefix f g h l p) (x : I) :
    (∫ y in J g l, a.center (y,x)) = L g l-col (lowerCut g) (σ l) a.O x := by
  unfold col O
  erw [integral_sub (integrable_const _)
    (a.bc.bd.comp (measurable_id.prodMk measurable_const)).int.integrableOn,
    setIntegral_const,smul_eq_mul,j_mass c b,mul_one,sub_sub_cancel]; rfl

end Marker
end Colouring.Continuum.Strip
