module

public import SharpTailRefined
public import TreeRefinedCharge

@[expose] public section


/-! The improved price inequality at the actual contact.
It retains the tail saving on the interval shared by the low ranks. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

theorem Onset.refined_price (o : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hb : middleMin s (flipOuter f) ≤ (lowerCut (flipOuter f):ℝ)-s) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := (s:ℝ)
    let K := 1-q-t+d
    let c := q-d
    let h := t-d
    let p := middleMin s f
    let b := middleMin s (flipOuter f)
    let U := middleMean s f
    let V := middleMean s (flipOuter f)
    let A := area f
    let B := area (flipOuter f)
    let a := commonArea f
    2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f) ≤
      K*(U*V+p*(h-p)+b*(c-b))-p*(B-p*B/h)-b*(A-b*a/h)
        -middleCost s f-middleCost s (flipOuter f) := by
  have ha := o.alt
  have ha' := flipOuter_alt ha
  have hq : s ≤ lowerCut f := (hs.trans_lt o.cuts.2.2.1).le
  have ht : s < lowerCut (flipOuter f) := hs.trans_lt o.cuts.2.2.2.1
  have hk := o.cuts.2.2.2.2.1
  have hk' : (lowerCut (flipOuter f):ℝ) + (lowerCut f:ℝ) < 1 := by rwa [add_comm]
  obtain ⟨hl,hr⟩ := o.low_class hs (o.high_rectangle hs)
  obtain ⟨hi,hi'⟩ := o.inverse_widths
  obtain ⟨hu,hu'⟩ := o.widths.2.2
  rw [← hs] at hu hu'
  have hu₀ := hu
  rw [sub_right_comm 1 (lowerCut f:ℝ) (lowerCut (flipOuter f):ℝ)] at hu₀
  have h₁ := middle_product ha hq ht.le hk
  have h₂ := middle_with_tail ha hk ht.le
  have h₃ := middle_with_tail ha' hk' hq
  have h₄ := tail_product_refined ha ht le_rfl (min_le_left _ _) hr hi' hu' (by
    filter_upwards [hi,hu] with y hy hy'
    intro h
    change (upperTrace f y:ℝ) ≤ reflectAbove s (lowerCut (flipOuter f))
    rw [reflectAbove_val ht.le]
    linarith only [hy h,hy' h])
  have h₅ := tail_product_refined ha' ht o.orient hb hl hi hu₀ (by
    filter_upwards [hi',hu'] with y hy hy'
    intro h
    change (upperTrace (flipOuter f) y:ℝ) ≤ reflectAbove s (lowerCut f)
    rw [reflectAbove_val hq]
    linarith only [hy h,hy' h])
  let q := lowerCut f
  let a := reflectAbove s (lowerCut (flipOuter f))
  have hqa : q ≤ a := by
    change (lowerCut f:ℝ) ≤ reflectAbove s (lowerCut (flipOuter f))
    rw [reflectAbove_val ht.le]
    linarith only [hk,s.2.1]
  have hh : upperProduct s f = ∫ x in Ioo s 1, opposing s f x := by
    have hu : Ioi s = Ioc s 1 := by
      ext x
      exact (and_iff_left (show x ≤ (1:I) from x.2.2)).symm
    rw [upperProduct,hu,integral_Ioc_eq_integral_Ioo]
    rfl
  have hI : Integrable (opposing s f) volume := opposing_int ha s
  rw [o.two_hinges hs,hh,split_interval hI hq (show q ≤ (1:I) from q.2.2),
    split_interval hI hqa (show a ≤ (1:I) from a.2.2),reflected_tail ha hq]
  dsimp only [area,commonArea] at h₁ h₂ h₃ h₄ h₅ ⊢
  have hff : flipOuter (flipOuter f) = f := rfl
  rw [hff] at h₃ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

#print axioms Onset.refined_price
end Colouring.Continuum
