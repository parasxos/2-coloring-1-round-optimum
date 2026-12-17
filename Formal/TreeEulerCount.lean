module

public import TreeEulerTerms
public import TreeEulerStrips

@[expose] public section


/-! R10. Cancellation of the prefix and all intermediate-band masses.
The argument uses the parent clone equation and the true prefix table. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem third_charge :
    (∫ v in Strip.band g ×ˢ Strip.band g, XX g h v) =
      (∫ v in Strip.band g ×ˢ Strip.band g, thirdTerm g h l v) +
      2*(l:ℝ)*(∫ v in Strip.band g ×ˢ Strip.band g, incoming g h l v) +
      2*(l:ℝ)*Large.gap g^2*q g := by
  have hh := c.blocks.meas
  have hw : (∫ v in Strip.band g ×ˢ Strip.band g, inX g h v) =
      ∫ v in Strip.band g ×ˢ Strip.band g, outX g h v :=
    boxes hh measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
  have hc : 2*(l:ℝ)*Large.gap g^2*q g =
      (∫ _ in Strip.band g ×ˢ Strip.band g, 2*(l:ℝ)*q g) := by
    rw [setIntegral_const,smul_eq_mul,Tree.vprod,band_mass a.term.sel]
    unfold Large.gap
    ring
  have h₁ := (thirdTerm_bd g l hh).int
  have h₂ := (incoming_bd g l hh).int.const_mul (2*(l:ℝ))
  have h₃ := integrable_const (μ:=(volume : Measure Pair)) (2*(l:ℝ)*q g)
  have h₄ := (inX_bd g hh).int.const_mul (3*(l:ℝ))
  have h₅ := (outX_bd g hh).int.const_mul (3*(l:ℝ))
  have hex (x : ℝ) : x + 3*(l:ℝ)*(∫ v in Strip.band g ×ˢ Strip.band g, inX g h v) -
      3*(l:ℝ)*(∫ v in Strip.band g ×ˢ Strip.band g, outX g h v) = x := by rw [hw,add_sub_cancel_right]
  refine Eq.trans ?_ (hex _)
  erw [hc,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁.integrableOn h₂.integrableOn,
    ← integral_add (h₁.add h₂).integrableOn h₃.integrableOn,
    ← integral_add ((h₁.add h₂).add h₃).integrableOn h₄.integrableOn,
    ← integral_sub (((h₁.add h₂).add h₃).add h₄).integrableOn h₅.integrableOn]
  apply setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [(strip_pairs a b c).2.2.2.2] with v hv h
  simp only [Pi.add_apply,XX,thirdTerm,hv h.1 h.2]
  unfold incoming prev
  ring

theorem marked_count :
    Large.gap g*(3*Tree.M (event h)-4*Tree.J (event h)) =
      extPay g + stripPay f g l + 2*(l:ℝ)*Large.gap g^2*(1-l) + interface g h l := by
  have hh := c.blocks.meas
  rw [← payout_eq g hh a.term.sel c.blocks.opt,
    integral_congr_ae (partition a.term.sel (pins a b c)),integrate_regions a.term.sel hh,
    add_assoc (extPay g),shifted a b c,strip_removed a b c,exclude_prefix a b c,
    first_charge a b c,second_charge a b c,third_charge a b c,unitInterval.coe_symm_eq,interface]
  ring

#print axioms marked_count
end Colouring.Continuum.Residual.Mark
