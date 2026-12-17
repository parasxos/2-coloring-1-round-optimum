module

public import StripMark
public import SharpStripCutoff

@[expose] public section


/-! A07. Exact changes of the one-mark score. Change the right,
middle and left actions in this order to retain all shared terms. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

open Stripe

lemma right_change (hh : Measurable h) {R : Stripe.Table} (hr : Bit R) :
    a.value h - score h a.left a.center R =
    ∫ p : Strip.Pair, (R p-a.right p)*(N h p.1 p.2+Stripe.row a.center p.2-1) := by
  have he {U : Table} (hu : Bit U) :
      hit U (fun p => a.center p.2) = ∫ p, U p*Stripe.row a.center p.2 := by
    rw [hit_row hu (a.bc.bd.comp measurable_snd)]
    rfl
  rw [value,score,score,he hr,he a.br,right_charge hh a.br,right_charge hh hr]
  have z := (Stripe.row_bd a.bc).comp (show Measurable (Prod.snd:Strip.Pair → I) by fun_prop)
  have he' (p : Strip.Pair) : (R p-a.right p)*(N h p.1 p.2+Stripe.row a.center p.2-1) =
      (N h p.1 p.2*R p-N h p.1 p.2*a.right p) +
      (R p*Stripe.row a.center p.2-a.right p*Stripe.row a.center p.2) - (R p-a.right p) := by ring
  simp_rw [he']
  have i₁ := ((N_bd hh).mul hr.bd).sub ((N_bd hh).mul a.br.bd)
  have i₂ := (hr.bd.mul z).sub (a.br.bd.mul z)
  erw [integral_sub (i₁.add i₂).int (hr.bd.sub a.br.bd).int,integral_add i₁.int i₂.int,
    integral_sub ((N_bd hh).mul hr.bd).int ((N_bd hh).mul a.br.bd).int,
    integral_sub (hr.bd.mul z).int (a.br.bd.mul z).int,integral_sub hr.bd.int a.br.bd.int]
  ring

lemma center_change {R U : Table} (hr : Bit R) (hu : Bit U) :
    score h a.left a.center R - score h a.left U R =
      ∫ p : Strip.Pair, (a.center p-U p)*(1-Stripe.col R p.1-Stripe.row a.left p.2) := by
  have he {V : Table} (hv : Bit V) :
      hit V (fun p => a.left p.2) = ∫ p, V p*Stripe.row a.left p.2 := by
    rw [hit_row hv (a.bl.bd.comp measurable_snd)]
    rfl
  rw [score,score,he hu,he a.bc,hit_col hr a.bc,hit_col hr hu]
  have z := (Stripe.row_bd a.bl).comp (show Measurable (Prod.snd:Strip.Pair → I) by fun_prop)
  have w := (Stripe.col_bd hr).comp (show Measurable (Prod.fst:Strip.Pair → I) by fun_prop)
  have he' (p : Strip.Pair) : (a.center p-U p)*(1-Stripe.col R p.1-Stripe.row a.left p.2) =
      a.center p-U p - (Stripe.col R p.1*a.center p-Stripe.col R p.1*U p) -
      (a.center p*Stripe.row a.left p.2-U p*Stripe.row a.left p.2) := by ring
  simp_rw [he']
  have i₁ := a.bc.bd.sub hu.bd
  have i₂ := (w.mul a.bc.bd).sub (w.mul hu.bd)
  have i₃ := (a.bc.bd.mul z).sub (hu.bd.mul z)
  erw [integral_sub (i₁.sub i₂).int i₃.int,integral_sub i₁.int i₂.int,
    integral_sub a.bc.bd.int hu.bd.int,
    integral_sub (w.mul a.bc.bd).int (w.mul hu.bd).int,
    integral_sub (a.bc.bd.mul z).int (hu.bd.mul z).int]
  ring

#print axioms right_change
#print axioms center_change
end Marker
end Colouring.Continuum.Strip
