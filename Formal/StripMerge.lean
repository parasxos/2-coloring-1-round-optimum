module

public import StripSingle
public import TreeSplitData

@[expose] public section


/-! A07. A competing marker placed in the innermost existing block.
Its score difference is exactly the ordered pair gain on that block. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

variable {r d : I}
def tailBit (r : I) := (Ioi r).indicator (1 : I → ℝ)

lemma tail_integral (r : I) : (∫ x, tailBit r x) = 1-(r:ℝ) := by
  rw [tailBit,integral_indicator_one measurableSet_Ioi,measureReal_def,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)]

open Classical in
def joinBit (S : Set Pair) (r : I) (v : Stripe.Table) :=
  S.piecewise (fun p => tailBit r p.2) v

lemma join_bit {v : Stripe.Table} {S : Set Pair} (hv : Stripe.Bit v) (hs : MeasurableSet S) (r : I) :
    Stripe.Bit (joinBit S r v) := by
  classical
  have hm : Measurable (joinBit S r v) :=
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).piecewise hs hv.bd.meas
  have he (v₀ : Pair) : joinBit S r v v₀ = 0 ∨ joinBit S r v v₀ = 1 := by
    by_cases h : v₀ ∈ S
    · simp only [joinBit,piecewise_eq_of_mem _ _ _ h,tailBit]
      by_cases hg : r < v₀.2 <;> simp [hg]
    simpa only [joinBit,piecewise_eq_of_notMem _ _ _ h] using hv.bit v₀
  refine ⟨Bounded.unit hm ?_,he⟩
  intro z
  rcases he z with h|h <;> simp [h]

lemma jb_idle {i : Pair} {S : Set Pair} {v : Stripe.Table} {r : I} (hi : i ∉ S) :
    joinBit S r v i = v i := by classical rw [joinBit,piecewise_eq_of_notMem _ _ _ hi]
lemma jb_on {i : Pair} {S : Set Pair} {v : Stripe.Table} {r : I} (hi : i ∈ S) :
    joinBit S r v i = tailBit r i.2 := by classical rw [joinBit,piecewise_eq_of_mem _ _ _ hi]

def join (a : Marker) (g : Rule) (d r : I) : Marker where
  left := a.left
  center := joinBit (Ioo d r ×ˢ univ) d a.center
  right := fun v => joinBit (Ioo d r ×ˢ univ) (lowerCut g) (a.right ∘ Prod.swap) v.swap
  bl := a.bl
  bc := join_bit a.bc (measurableSet_Ioo.prod MeasurableSet.univ) d
  br := by
    have he : Stripe.Bit (a.right ∘ Prod.swap) := ⟨a.br.bd.comp measurable_swap,fun v => a.br.bit v.swap⟩
    have hh := join_bit (S:=Ioo d r ×ˢ univ) he (measurableSet_Ioo.prod MeasurableSet.univ) (lowerCut g)
    exact ⟨hh.bd.comp measurable_swap,fun v => hh.bit v.swap⟩

def payoff (h : Rule) (a : Marker) (i x y : I) :=
  (1-(x:ℝ))+(1-(y:ℝ))-(1-(x:ℝ))*(1-(y:ℝ))-
    (∫ z in Ioi x, N h z i)-(∫ z in Ioi y, Stripe.row a.left z)

lemma pair_pay {v : Marker} (_hh : Measurable h) {x y : I}
    (hr : ∀ᵐ z, v.right (z,i) = tailBit x z)
    (hc : ∀ᵐ z, v.center (i,z) = tailBit y z) :
    Stripe.pairVal h a.left v.center v.right i = payoff h a i x y := by
  have e₁ : Stripe.row v.center i = 1-(y:ℝ) := (integral_congr_ae hc).trans (tail_integral _)
  have e₂ : Stripe.col v.right i = 1-(x:ℝ) := (integral_congr_ae hr).trans (tail_integral _)
  have e₃ : (∫ z, N h z i * v.right (z,i)) = ∫ z in Ioi x, N h z i := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    rw [hz]; by_cases h : x<z <;> simp [tailBit,h]
  have e₄ : (∫ z, v.center (i,z) * Stripe.row a.left z) = ∫ z in Ioi y, Stripe.row a.left z := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hc] with z hz
    rw [hz]; by_cases h : y<z <;> simp [tailBit,h]
  rw [Stripe.pairVal,payoff,e₁,e₂,e₃,e₄]
  ring

lemma join_pay (hh : Measurable h) (g : Rule) (hi : i ∈ Ioo d r) :
    Stripe.pairVal h a.left (a.join g d r).center (a.join g d r).right i =
      payoff h a i (lowerCut g) d := by
  refine a.pair_pay (v:=a.join g d r) hh ?_ ?_ <;> filter_upwards with z <;>
    exact jb_on (show (i,z) ∈ Ioo d r ×ˢ (univ : Set I) from ⟨hi,mem_univ _⟩)

lemma join_idle (h g : Rule) (hi : i ∉ Ioo d r) :
    Stripe.pairVal h a.left (a.join g d r).center (a.join g d r).right i =
      Stripe.pairVal h a.left a.center a.right i := by
  have he (z : I) : (a.join g d r).right (z,i) = a.right (z,i) ∧
      (a.join g d r).center (i,z) = a.center (i,z) := by
    have ht : (i,z) ∉ Ioo d r ×ˢ (univ : Set I) := fun h => hi h.1
    simp only [join,Prod.swap_prod_mk,jb_idle ht,
      Function.comp_apply,and_self]
  simp only [Stripe.pairVal,Stripe.row,Stripe.col,(he _).1,(he _).2]

#print axioms join_pay
#print axioms join_idle
end Marker
end Colouring.Continuum.Strip
