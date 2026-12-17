module

public import StrictWeightedData

@[expose] public section


/-! W07. Direct restriction to any measurable subset of ranks gives both moments by Fubini. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

variable {S T₁ T₂:Set I} {V:T→ℝ}
lemma paid_bd (hh:Measurable h) : Bounded (fun v:T => 1-bits h v) :=
  Bounded.one.sub (Collapse.bbits hh)

lemma prior_bd (hh:Measurable h) (hs:MeasurableSet S) : Bounded (paidPrior h S) := by
  have he : paidPrior h S = fun v => volume.real S - Mark.prev h S v := by
    funext v
    unfold paidPrior Mark.prev
    erw [integral_sub (integrable_const _) ((Collapse.bbits hh).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [he]
  exact (Bounded.const _).sub (Mark.prev_bd hh hs)
lemma after_bd (hh:Measurable h) (hs:MeasurableSet S) : Bounded (paidAfter h S) := by
  have he : paidAfter h S = fun v => paidPrior (flipOuter h) S v.swap := by
    funext v
    apply integral_congr_ae
    filter_upwards with z
    rfl
  rw [he]
  exact (prior_bd (flipOuter_meas hh) hs).comp measurable_swap

lemma triple_first (hv:Bounded V) (S T₁ T₂:Set I) :
    (∫ v in S ×ˢ T₁ ×ˢ T₂,V v) = ∫ p in T₁ ×ˢ T₂,∫ x in S,V (x,p) := by
  rw [Measure.volume_eq_prod (α:=I) (β:=Pair),←Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict,←Measure.volume_eq_prod];exact hv.int.integrableOn)]

lemma triple_last (hv:Bounded V) {S T₁ T₂:Set I} (hs:MeasurableSet T₂) :
    (∫ v in S ×ˢ T₁ ×ˢ T₂,V v) = ∫ p in S ×ˢ T₁,∫ x in T₂,V (p.1,p.2,x) := by
  erw [Measure.volume_eq_prod (α:=I) (β:=Pair),setIntegral_prod _ hv.int.integrableOn]
  have hi : Bounded (fun p:Pair => ∫ x in T₂,V (p.1,p.2,x)) := by
    have hu := hv.comp (show Measurable (fun z:Pair×I => (z.1.1,z.1.2,z.2)) from
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have h₀ : (fun p:Pair => ∫ x in T₂,V (p.1,p.2,x)) =
        fun p:Pair => ∫ x:I, {z:Pair×I|z.2∈T₂}.indicator (fun z=>V (z.1.1,z.1.2,z.2)) (p,x) := by
      funext p
      rw [←integral_indicator hs]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx:x∈T₂ <;> simp [indicator,hx])
    rw [h₀]
    exact (hu.indicator (hs.preimage measurable_snd)).row
  erw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ hi.int.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  erw [setIntegral_prod _
    (hv.comp (measurable_const.prodMk measurable_id)).int.integrableOn]
  rfl

lemma event_count (hh:Measurable h) (hs:MeasurableSet S) :
    Tree.M ((event h)ᶜ ∩ (S ×ˢ S ×ˢ S))=upperMass h S ∧
    Tree.J ((event h)ᶜ ∩ (S ×ˢ S ×ˢ S))=collision h S := by
  have he := (event_meas hh).compl
  have h₀ (v:T) : (event h)ᶜ.indicator (1:T→ℝ) v=1-bits h v := by
    by_cases hw:v∈event h <;> simp [bits,hw]
  constructor
  · rw [Tree.M,← OneFlat.restrict_mass he,← integral_indicator_one he]
    exact integral_congr_ae (Eventually.of_forall h₀)
  let W := fun v:Tree.Quad => (1-bits h (Tree.left v))*(1-bits h v.2)
  have hw : Bounded W := ((paid_bd hh).comp Tree.left_meas).mul ((paid_bd hh).comp measurable_snd)
  have hi : Tree.J ((event h)ᶜ ∩ (S ×ˢ S ×ˢ S)) = ∫ v in S ×ˢ S ×ˢ S ×ˢ S,W v := by
    erw [Tree.J,OneFlat.both_cube,←OneFlat.restrict_mass (Tree.both_meas he),
      ← integral_indicator_one (Tree.both_meas he)]
    apply integral_congr_ae
    filter_upwards with v
    unfold W
    rw [←h₀,←h₀]
    by_cases h₁: Tree.left v∈event h <;> by_cases h₂:v.2∈event h <;>
      simp [Tree.both,h₁,h₂]
  rw [hi,Measure.volume_eq_prod (α:=I) (β:=T),←Measure.prod_restrict,integral_prod_symm _
    (by rw [Measure.prod_restrict,←Measure.volume_eq_prod];exact hw.int.integrableOn)]
  have he' : (fun v:T => ∫ z in S,W (z,v)) = fun v => paidPrior h S (v.1,v.2.1)*(1-bits h v) := by
    funext v
    rw [paidPrior,←integral_mul_const]
    rfl
  rw [he',triple_last (((prior_bd hh hs).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (paid_bd hh)) hs]
  unfold collision
  apply integral_congr_ae
  filter_upwards with v
  rw [paidAfter,←integral_const_mul]

#print axioms event_count


end Colouring.Continuum.Residual.Arms
