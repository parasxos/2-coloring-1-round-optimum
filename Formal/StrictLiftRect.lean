import StrictLiftEvent

/-! W11–W18. Pure zero area makes each gate a rectangle for arbitrary absolutely continuous input laws. -/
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

lemma power3_rect (v:I→ℝ) (S T₁ T₂:Set I) :
    (∫ p in S ×ˢ T₁ ×ˢ T₂,power₃ v p)=mass v S*(mass v T₁*mass v T₂) := by
  rw [Measure.volume_eq_prod (α:=I) (β:=Pair),←Measure.prod_restrict,
    show (∫ p:T,power₃ v p ∂(volume.restrict S).prod (volume.restrict (T₁ ×ˢ T₂))) =
      mass v S*(∫ u in T₁ ×ˢ T₂,power₂ v u) from integral_prod_mul v (power₂ v),
    Measure.volume_eq_prod (α:=I) (β:=I),←Measure.prod_restrict,
    show (∫ u:Pair,power₂ v u ∂(volume.restrict T₁).prod (volume.restrict T₂))=
      mass v T₁*mass v T₂ from integral_prod_mul v v]

lemma power4_rect (v:I→ℝ) (S T₁ T₂ T₃:Set I) :
    (∫ p in S ×ˢ T₁ ×ˢ T₂ ×ˢ T₃,Tree.power₄ v p)=mass v S*(mass v T₁*(mass v T₂*mass v T₃)) := by
  rw [Measure.volume_eq_prod (α:=I) (β:=T),←Measure.prod_restrict,
    show (∫ p:Tree.Quad,Tree.power₄ v p ∂(volume.restrict S).prod (volume.restrict (T₁ ×ˢ T₂ ×ˢ T₃))) =
      mass v S*(∫ u in T₁ ×ˢ T₂ ×ˢ T₃,power₃ v u) from integral_prod_mul v (power₃ v),
    power3_rect]

variable {d:I}
include a c
lemma last_rect (d r:I) : endSet g d r=ᵐ[volume]
    Strip.band g ×ˢ Ioo (lowerCut g) r ×ˢ Ioo d r := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (CrossStrip.pins a c.pure)]
    with p hp
  apply propext
  refine ⟨fun h=>⟨h.1.1.1,⟨h.1.1.high,h.1.2⟩,h.2⟩,fun h=>?_⟩
  exact ⟨⟨⟨h.1,(hp h.1.2).2.trans_lt h.2.1.1⟩,h.2.1.2⟩,h.2.2⟩

lemma product_rect (d r:I) : productSet g d r=ᵐ[volume]
    Strip.band g ×ˢ Ioo (lowerCut g) r ×ˢ Ioo d r ×ˢ tailSet g d := by
  have ml : MeasurePreserving Tree.left volume volume := measurePreserving_snd.comp Tree.rot_pres
  filter_upwards [ml.quasiMeasurePreserving.ae (last_rect a c d r)] with p hp
  apply propext
  change Tree.left p∈endSet g d r ∧ p.2.2.2∈tailSet g d ↔ _
  rw [iff_of_eq hp]
  exact ⟨fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

#print axioms product_rect


end Colouring.Continuum.Residual.Arms.Lift
