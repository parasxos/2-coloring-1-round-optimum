module

public import SharpTailControl

@[expose] public section


/-! C13. Reduce the upper correction to two actual middle charges.
Both orientations use the same cuts and the same middle length. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

theorem middle_bounds (ha : Alternating f) (ht : s ≤ lowerCut (flipOuter f))
    (hk : (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1) :
    0 ≤ middleMin s f ∧ middleMin s f ≤ middleMean s f ∧
      middleMean s f ≤ 1 - (lowerCut f:ℝ) := by
  let a := reflectAbove s (lowerCut (flipOuter f))
  let q := lowerCut f
  let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
  have he : (a:ℝ)-q = K := by
    unfold K a q
    rw [reflectAbove_val ht]
    ring
  have hp : 0 < K := by unfold K; linarith only [hk,s.2.1]
  have hqa : q ≤ a := (sub_nonneg.mp (he.trans_ge hp.le) : (q:ℝ) ≤ a)
  have hv : volume.real (Ioo q a) = K := (massIoo hqa).trans he
  have hi := tailWidth_int ha
  have hb (x : I) (hx : x ∈ Ioo q a) :
      middleMin s f ≤ tailWidth f x ∧ tailWidth f x ≤ 1 - (q:ℝ) := by
    refine ⟨le_trans (min_le_right _ _) (tailWidth_anti ha hx.2.le),?_⟩
    exact sub_le_sub_left (show (q:ℝ) ≤ upperTrace f x from
      lowerCut_le_upperTrace f ((show (0:I) ≤ q from q.2.1).trans_lt hx.1)) _
  have h₁ := setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioo
    (fun x hx => (hb x hx).1)
  have h₂ := setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Ioo
    (fun x hx => (hb x hx).2)
  rw [setIntegral_const,hv,smul_eq_mul,mul_comm] at h₁ h₂
  exact ⟨le_min (sub_nonneg.mpr ht) (tailWidth_box _ _).1,
    (le_div_iff₀ hp).mpr h₁,(div_le_iff₀ hp).mpr h₂⟩

theorem upper_price (ha : Alternating f) (hs : 0 < s) (hq : s ≤ lowerCut f)
    (ht : s ≤ lowerCut (flipOuter f))
    (hk : (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1)
    (hr : ∀ᵐ y : I, y < lowerCut f →
      upperTrace f y ≤ reflectAbove s (lowerCut (flipOuter f)))
    (hv : ∀ᵐ x : I, x < lowerCut (flipOuter f) →
      upperTrace (flipOuter f) x ≤ reflectAbove s (lowerCut f)) :
    let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    let h := (lowerCut (flipOuter f):ℝ)-(s:ℝ)
    let c := (lowerCut f:ℝ)-(s:ℝ)
    let p := middleMin s f
    let b := middleMin s (flipOuter f)
    upperProduct s f - upperLoss s f - upperLoss s (flipOuter f) ≤
      K*(middleMean s f*middleMean s (flipOuter f)+p*(h-p)+b*(c-b)) -
        middleCost s f - middleCost s (flipOuter f) := by
  have hk' : (lowerCut (flipOuter f):ℝ) + (lowerCut f:ℝ) < 1 := by rwa [add_comm]
  have ha' := flipOuter_alt ha
  have h₁ := middle_product ha hq ht hk
  have h₂ := middle_with_tail ha hk ht
  have h₃ := middle_with_tail ha' hk' hq
  have h₄ := tail_product_bound ha hs ht hk hr
  have h₅ := tail_product_bound ha' hs hq hk' hv
  let q := lowerCut f
  let a := reflectAbove s (lowerCut (flipOuter f))
  have hqa : q ≤ a := by
    change (lowerCut f:ℝ) ≤ reflectAbove s (lowerCut (flipOuter f))
    rw [reflectAbove_val ht]
    linarith only [hk,s.2.1]
  have hh : upperProduct s f = ∫ x in Ioo s 1, opposing s f x := by
    have hu : Ioi s = Ioc s 1 := by
      ext x
      exact (and_iff_left (show x ≤ (1:I) from x.2.2)).symm
    rw [upperProduct,hu,integral_Ioc_eq_integral_Ioo]
    rfl
  have hi : Integrable (opposing s f) volume := opposing_int ha s
  rw [hh,split_interval hi hq (show q ≤ (1:I) from q.2.2),
    split_interval hi hqa (show a ≤ (1:I) from a.2.2),reflected_tail ha hq]
  dsimp only at h₁ h₂ h₃ h₄ h₅ ⊢
  have hff : flipOuter (flipOuter f) = f := rfl
  rw [hff] at h₃ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem Onset.inverse_widths (a : Onset τ f) :
    (∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f) ∧
    (∀ᵐ y : I, y < lowerCut (flipOuter f) →
      width (flipOuter f) y = (upperTrace (flipOuter f) y:ℝ) - lowerCut (flipOuter f)) := by
  obtain ⟨hb,hb'⟩ := a.cuts.2.2.2.2.2
  have hr := a.no_ties.and a.response
  constructor
  · filter_upwards [bottom_inversion a.alt a.pos a.lt hb hr] with y hy
    intro h
    have he : 1 - (upperTrace f y:ℝ) = wL f y := hy h
    unfold width
    linarith only [he]
  · filter_upwards [bottom_inversion (flipOuter_alt a.alt) a.pos a.lt
      (fun x y hx hy => hb' y x hy hx) (flipOuter_strict hr)] with y hy
    intro h
    have he : 1 - (upperTrace (flipOuter f) y:ℝ) = wL (flipOuter f) y := hy h
    unfold width
    linarith only [he]

theorem Onset.price_control (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    let h := (lowerCut (flipOuter f):ℝ)-(s:ℝ)
    let c := (lowerCut f:ℝ)-(s:ℝ)
    let p := middleMin s f
    let b := middleMin s (flipOuter f)
    2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f) ≤
      K*(middleMean s f*middleMean s (flipOuter f)+p*(h-p)+b*(c-b)) -
        middleCost s f - middleCost s (flipOuter f) := by
  have hq : s ≤ lowerCut f := (hs.trans_lt a.cuts.2.2.1).le
  have ht : s ≤ lowerCut (flipOuter f) := (hs.trans_lt a.cuts.2.2.2.1).le
  have hp : 0 < s := (sub_pos.mpr a.lt).trans_eq hs.symm
  obtain ⟨he,hv⟩ := a.inverse_widths
  obtain ⟨ht1,ht2⟩ := a.widths.2.2
  rw [a.two_hinges hs]
  apply upper_price a.alt hp hq ht a.cuts.2.2.2.2.1
  · filter_upwards [he,ht1] with y hy hy'
    intro h
    change (upperTrace f y:ℝ) ≤ reflectAbove s (lowerCut (flipOuter f))
    rw [reflectAbove_val ht]
    linarith only [hy h,hy' h,hs]
  · filter_upwards [hv,ht2] with y hy hy'
    intro h
    change (upperTrace (flipOuter f) y:ℝ) ≤ reflectAbove s (lowerCut f)
    rw [reflectAbove_val hq]
    linarith only [hy h,hy' h,hs]

#print axioms Onset.price_control
end Colouring.Continuum
