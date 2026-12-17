module

public import StrictAnchorFinal

@[expose] public section


/-! W11–W18. Raw weighted moments on arbitrary measurable subsets of the parent. -/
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

def mass (v:I→ℝ) (S:Set I) := ∫ x in S,v x
def power₂ (v:I→ℝ) (p:Pair) := v p.1*v p.2
def power₃ (v:I→ℝ) (p:T) := v p.1*power₂ v p.2
def box (v:I→ℝ) (S T₁:Set I) (V:Pair→ℝ) := ∫ p in S ×ˢ T₁,power₂ v p*V p
def before (v:I→ℝ) (S:Set I) (F:T→ℝ) (p:Pair) := ∫ x in S,v x*F (x,p)
def after (v:I→ℝ) (S:Set I) (F:T→ℝ) (p:Pair) := ∫ x in S,v x*F (p.1,p.2,x)
def triple (v:I→ℝ) (S:Set I) (F:T→ℝ) := ∫ p in S ×ˢ S ×ˢ S,power₃ v p*F p
def joint (v:I→ℝ) (S:Set I) (F:T→ℝ) :=
  box v S S fun p=>before v S F p*after v S F p
def value (v:I→ℝ) (S:Set I) (F:T→ℝ) (k:ℝ) := k*triple v S F-joint v S F

variable (hv:Bounded v)
include hv
lemma pow2 : Bounded (power₂ v) := (hv.comp measurable_fst).mul (hv.comp measurable_snd)
lemma pow3 : Bounded (power₃ v) := (hv.comp measurable_fst).mul ((pow2 hv).comp measurable_snd)
lemma pow4 : Bounded (Tree.power₄ v) := (hv.comp measurable_fst).mul ((pow3 hv).comp measurable_snd)
omit hv in
lemma pow4_total (S:Set I) :
    (∫ p in S ×ˢ S ×ˢ S ×ˢ S,Tree.power₄ v p)=mass v S^4 := by
  let W₂:=power₂ v
  let W₃:=power₃ v
  have he : (∫ p in S ×ˢ S,W₂ p)=mass v S*mass v S := by
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact integral_prod_mul v v
  have hh : (∫ p in S ×ˢ S ×ˢ S,W₃ p)=mass v S*(∫ p in S ×ˢ S,W₂ p) := by
    rw [Measure.volume_eq_prod (α:=I) (β:=Pair),←Measure.prod_restrict]
    exact integral_prod_mul v W₂
  rw [Measure.volume_eq_prod (α:=I) (β:=T),←Measure.prod_restrict,
    show (∫ p:Tree.Quad,Tree.power₄ v p ∂(volume.restrict S).prod (volume.restrict (S ×ˢ S ×ˢ S)))=
      mass v S*(∫ p in S ×ˢ S ×ˢ S,W₃ p) from integral_prod_mul v W₃,hh,he]
  ring

lemma before_bd (hs:MeasurableSet S) (hf:Bounded F) : Bounded (before v S F) := by
  have he := ((hv.comp measurable_snd).mul (hf.comp (measurable_snd.prodMk measurable_fst)))
  have h₀ : before v S F = fun p=>∫ x,(Prod.snd ⁻¹' S : Set (Pair×I)).indicator
      (fun z=>v z.2*F (z.2,z.1)) (p,x) := by
    funext p
    rw [before,←integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h:x∈S <;> simp [indicator,h]
  rw [h₀]
  exact (he.indicator (hs.preimage measurable_snd)).row

lemma after_bd (hs:MeasurableSet S) (hf:Bounded F) : Bounded (after v S F) := by
  have he := ((hv.comp measurable_snd).mul
    (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))
  have h₀ : after v S F = fun p=>∫ x,(Prod.snd ⁻¹' S : Set (Pair×I)).indicator
      (fun z=>v z.2*F (z.1.1,z.1.2,z.2)) (p,x) := by
    funext p
    rw [after,←integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h:x∈S <;> simp [indicator,h]
  rw [h₀]
  exact (he.indicator (hs.preimage measurable_snd)).row

#print axioms pow4_total
#print axioms before_bd
#print axioms after_bd


end Colouring.Continuum.Residual.Arms.Lift
