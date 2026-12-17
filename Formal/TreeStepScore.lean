module

public import TreeStepLow

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (prev nextW)
variable {S T₁ T₂:Set I} {k:ℝ}


/-! Score on a restricted cube written as an integral over ordered pairs. -/

def rev (f:Rule) : Rule:=fun p=> !(f p)
lemma rev_meas (hf:Measurable f) : Measurable (rev f) :=
  (measurable_of_finite (fun x:Bool=> !x)).comp hf
lemma rev_rev (f:Rule) : rev (rev f)=f := by ext x;simp [rev]
lemma rev_bit (f:Rule) (v:T) : bits (rev f) v=1-bits f v := by
  cases h:f v <;> simp [bits,event,Set.indicator,rev,h]

def box (f:Rule) (S:Set I) (k:ℝ) (p:Pair) :=
  Mark.prev f S p*(k-nextW f S p)
def priceAt (f:Rule) (S:Set I) (k:ℝ) := ∫ p in S ×ˢ S,box f S k p

lemma next_bd (hf:Measurable f) (hS:MeasurableSet S) : Bounded (nextW f S) :=
  (Mark.prev_bd (flipOuter_meas hf) hS).comp measurable_swap
lemma box_bd (hf:Measurable f) (hS:MeasurableSet S) (k:ℝ) : Bounded (box f S k) :=
  (Mark.prev_bd hf hS).mul ((Bounded.const _).sub (next_bd hf hS))

lemma rev_price (hf:Measurable f) (hS:MeasurableSet S) (k:ℝ) :
    priceAt (rev f) S k = Arms.value f S k := by
  have he : Mark.prev (rev f) S = paidPrior f S := by
    funext p;unfold Mark.prev W paidPrior;simp_rw [rev_bit]
  have he' : nextW (rev f) S=paidAfter f S := by
    funext p;unfold nextW W paidAfter;simp_rw [rev_bit]
  have hi:=prior_bd hf hS
  have hu : (∫ p in S ×ˢ S,paidPrior f S p)=upperMass f S:=
    (triple_first (paid_bd hf) S S S).symm
  unfold priceAt box
  simp_rw [he,he',mul_sub]
  rw [integral_sub (hi.int.mul_const _).integrableOn ((hi.mul
      (after_bd hf hS)).int.integrableOn),integral_mul_const,hu,mul_comm]
  rfl

open Large (hcube)
open Colouring.Tree (M)
lemma price_eq (hf:Measurable f) (hS:MeasurableSet S) (k:ℝ) :
    priceAt f S k=k*M (event f ∩ hcube S)-Tree.J (event f ∩ hcube S) := by
  have hr:=rev_meas hf
  have hv:=rev_price hr hS k
  rw [rev_rev] at hv
  obtain ⟨hm,hj⟩:=event_count hr hS
  have hx:(event (rev f))ᶜ=event f:=by ext x;simp [event,rev]
  rw [hv,Arms.value,←hm,←hj,hx]
  rfl

lemma flip_price (hf:Measurable f) (hS:MeasurableSet S) (k:ℝ) :
    priceAt (rev f) S (2*volume.real S-k) =
      priceAt f S k+(volume.real S-k)*volume.real S^3 := by
  have hr : MeasurableSet (event f ∩ hcube S) := (event_meas hf).inter (hS.prod (hS.prod hS))
  have he : event (rev f) ∩ hcube S = hcube S \ (event f ∩ hcube S) := by
    ext x;cases e:f x <;> simp [event,rev,e]
  obtain ⟨hm,hj⟩:=Large.interval_flip hS hr inter_subset_right
  rw [price_eq (rev_meas hf) hS,price_eq hf hS,he,hm,hj]
  ring

#print axioms flip_price

end Colouring.Continuum.Residual.Arms.Step

