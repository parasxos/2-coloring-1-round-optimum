module

public import TreeTopHinge

@[expose] public section


/-!
M04. Evaluate a three-action insertion by integrating out the unique
unshared coordinate in each collision. This also applies to a limiting
action whose center section is not a slice at an ordinary type.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Action

open Colouring.Tree
abbrev Pair := I × I
abbrev Y := Fin 3 → I
abbrev val (p : Y → Bool) := ∫ y, bit (p y)
abbrev one (A : Set Pair) := A.indicator (1 : Pair → ℝ)
def row (A : Set Pair) (x : I) := volume.real {z | (x,z) ∈ A}
def col (A : Set Pair) (x : I) := volume.real {z | (z,x) ∈ A}

lemma row_meas {A : Set Pair} (h : MeasurableSet A) : Measurable (row A) :=
  (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal
lemma col_meas {A : Set Pair} (h : MeasurableSet A) : Measurable (col A) :=
  (measurable_measure_prodMk_right (μ := volume) h).ennreal_toReal

lemma one_meas {A : Set Pair} (h : MeasurableSet A) : Measurable (one A) :=
  measurable_const.indicator h

lemma one_int {A : Set Pair} (h : MeasurableSet A) : Integrable (one A) volume :=
  (integrable_const 1).indicator h

lemma score_mean {a : I → I → Bool} {A : Set Pair}
    (ha : MeasurableSet A) (he : ∀ x y, a x y = true ↔ (x,y) ∈ A) :
    val (fun y => a (y 1) (y 2)) = ∫ p, one A p := by
  have mp : MeasurePreserving (fun y : Y => (y 1,y 2)) volume volume :=
    measurePreserving_snd.comp triple_pres
  rw [← mp.map_eq,integral_map mp.aemeasurable (one_meas ha).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : (y 1,y 2) ∈ A <;> simp [bit,one,indicator,he,h]

private lemma cprod {G : Set T} (hg : MeasurableSet G) {b : Y → Bool}
    (h : ∀ y, b y = true ↔ (y 0,y 1,y 2) ∈ G) :
    val b = volume.real G := by
  rw [← triple_pres.measureReal_preimage hg.nullMeasurableSet,← integral_indicator_one
    (hg.preimage triple_pres.measurable)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases e : (y 0,y 1,y 2) ∈ G <;> simp [bit,indicator,h,e]

lemma left_cost {a : I → I → Bool} {A : Set Pair} {g : Rule}
    (ha : MeasurableSet A) (he : ∀ x y, a x y = true ↔ (x,y) ∈ A) (hg : MeasurableSet (event g)) :
    val (fun y => a (y 0) (y 1) && g (y 0,y 1,y 2)) =
      ∫ p, one A p * Tree.outgoing (event g) p := by
  let G := {p : T | (p.1,p.2.1) ∈ A} ∩ event g
  have hm : MeasurableSet G := (ha.preimage (measurable_fst.prodMk measurable_snd.fst)).inter hg
  rw [cprod hm (by intro y; simp [he,G,event])]
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have hp := hm.preimage mp.measurable
  erw [← mp.measureReal_preimage hm.nullMeasurableSet,← integral_indicator_one hp,
    Measure.volume_eq_prod,integral_prod _ ((integrable_const 1).indicator hp)]
  apply integral_congr_ae
  filter_upwards with p
  have hc : MeasurableSet {z | (p.1,p.2,z) ∈ event g} :=
    hg.preimage (show Measurable fun z => (p.1,p.2,z) by fun_prop)
  rw [Tree.outgoing,← integral_indicator_one hc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : p ∈ A <;> simp [G,one,indicator,e] <;> (split_ifs <;> grind)

lemma right_cost {a : I → I → Bool} {A : Set Pair} {g : Rule}
    (ha : MeasurableSet A) (he : ∀ x y, a x y = true ↔ (x,y) ∈ A) (hg : MeasurableSet (event g)) :
    val (fun y => g (y 0,y 1,y 2) && a (y 1) (y 2)) =
      ∫ p, one A p * Tree.incoming (event g) p := by
  let G := event g ∩ (Prod.snd ⁻¹' A)
  have hm : MeasurableSet G := hg.inter (ha.preimage measurable_snd)
  erw [cprod hm (by intro y; simp [he,G,event]),← integral_indicator_one hm,
    Measure.volume_eq_prod,integral_prod_symm _ ((integrable_const 1).indicator hm)]
  apply integral_congr_ae
  filter_upwards with p
  have hc : MeasurableSet {z | (z,p) ∈ event g} :=
    hg.preimage (show Measurable fun z => (z,p) by fun_prop)
  rw [Tree.incoming,← integral_indicator_one hc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : p ∈ A <;> simp [G,one,indicator,e] <;> (split_ifs <;> grind)

def outer (τ : ℝ) (A : Set Pair) (F : Pair → ℝ) :=
  τ*(∫ p, one A p) - ∫ p, one A p * F p

def inner (τ : ℝ) (L C R : Set Pair) :=
  τ*(∫ p, one C p) - (∫ p, one C p * row L p.2) - ∫ p, one C p * col R p.1

theorem action_formula {f : Rule} (hf : Measurable f) (τ : ℝ) (a : Actions)
    {L C R : Set Pair} (hl : MeasurableSet L) (hc : MeasurableSet C) (hr : MeasurableSet R)
    (el : ∀ x y, a.L x y = true ↔ (x,y) ∈ L)
    (ec : ∀ x y, a.C x y = true ↔ (x,y) ∈ C)
    (er : ∀ x y, a.R x y = true ↔ (x,y) ∈ R) :
    actionScore τ f a =
      outer τ L (Tree.outgoing (event f)) + outer τ R (Tree.incoming (event f)) + inner τ L C R := by
  let g : Rule := fun p => a.L p.2.1 p.2.2
  let h : Rule := fun p => a.R p.1 p.2.1
  have eg : event g = Prod.snd ⁻¹' L := by ext p; exact el _ _
  have eh : event h = (fun p : T => (p.1,p.2.1)) ⁻¹' R := by ext p; exact er _ _
  have mg : MeasurableSet (event g) := eg ▸ hl.preimage measurable_snd
  have mh : MeasurableSet (event h) := eh ▸ hr.preimage (measurable_fst.prodMk measurable_snd.fst)
  have h1 := left_cost hc ec mg
  have h2 := right_cost hc ec mh
  rw [eg] at h1
  rw [eh] at h2
  have e1 : val (fun y => a.C (y 0) (y 1) && a.L (y 1) (y 2)) =
      ∫ p, one C p * row L p.2 := h1
  have e2 : val (fun y => a.R (y 0) (y 1) && a.C (y 1) (y 2)) =
      ∫ p, one C p * col R p.1 := h2
  change τ*(val (fun y => a.L (y 1) (y 2)) + val (fun y => a.C (y 1) (y 2)) +
    val (fun y => a.R (y 1) (y 2))) -
    (val (fun y => a.L (y 0) (y 1) && f (y 0,y 1,y 2)) +
      val (fun y => a.C (y 0) (y 1) && a.L (y 1) (y 2)) +
      val (fun y => a.R (y 0) (y 1) && a.C (y 1) (y 2)) +
      val (fun y => f (y 0,y 1,y 2) && a.R (y 1) (y 2))) = _
  rw [score_mean hl el,score_mean hc ec,score_mean hr er,left_cost hl el (event_meas hf),
    right_cost hr er (event_meas hf),e1,e2,outer,outer,inner]
  ring

end Colouring.Continuum.Action
#print axioms Colouring.Continuum.Action.action_formula
