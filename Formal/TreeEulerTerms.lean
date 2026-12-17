module

public import TreeEulerBoxes

@[expose] public section


/-! R10. Source of the unscaled interface functional. The density of the
intermediate ranks has not been normalized, so a factor of the gap remains. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def firstTerm (g h : Rule) (l : I) (v : Pair) :=
  (q g-l-incoming g h l v)*outX g h v
def secondTerm (g h : Rule) (l : I) (v : Pair) :=
  -(2*outX g h v*incoming g h l v)
def thirdTerm (g h : Rule) (l : I) (v : Pair) :=
  (2*(q g-l)-3*outX g h v)*incoming g h l v+(3*(q g-l)-4*outX g h v)*inX g h v

def interface (g h : Rule) (l : I) :=
  (∫ v in Strip.J g l ×ˢ Strip.J g l, firstTerm g h l v) +
  (∫ v in Strip.J g l ×ˢ Strip.band g, secondTerm g h l v) +
  (∫ v in Strip.band g ×ˢ Strip.band g, thirdTerm g h l v)

lemma firstTerm_bd (g : Rule) (l : I) (hh : Measurable h) :
    Bounded (firstTerm g h l) :=
  ((Bounded.const _).sub (incoming_bd g l hh)).mul (outX_bd g hh)
lemma secondTerm_bd (g : Rule) (l : I) (hh : Measurable h) :
    Bounded (secondTerm g h l) := by
  unfold secondTerm
  simpa only [neg_one_mul] using (Bounded.const (-1)).mul
    (((Bounded.const 2).mul (outX_bd g hh)).mul (incoming_bd g l hh))
lemma thirdTerm_bd (g : Rule) (l : I) (hh : Measurable h) :
    Bounded (thirdTerm g h l) :=
  (((Bounded.const _).sub ((Bounded.const _).mul (outX_bd g hh))).mul
    (incoming_bd g l hh)).add
      (((Bounded.const _).sub ((Bounded.const _).mul (outX_bd g hh))).mul (inX_bd g hh))

include a b c
theorem first_charge :
    (∫ v in Strip.J g l ×ˢ Strip.J g l, firstPart g h v) =
      (∫ v in Strip.J g l ×ˢ Strip.J g l, firstTerm g h l v) -
      2*Large.gap g*(∫ v in Strip.J g l ×ˢ Strip.band g, incoming g h l v) := by
  have hh := c.blocks.meas
  have hw : (∫ v in Strip.J g l ×ˢ Strip.band g, incoming g h l v) =
      ∫ v in Strip.J g l ×ˢ Strip.J g l, outX g h v :=
    boxes hh measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
  rw [hw,← integral_const_mul,← integral_sub (firstTerm_bd g l hh).int.integrableOn
    ((outX_bd g hh).int.const_mul _).integrableOn]
  apply setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [interior a b c] with v hv h
  rw [firstPart,firstTerm,hv h.1 h.2]
  ring

theorem second_charge :
    (∫ v in Strip.J g l ×ˢ Strip.band g, secondPart g h v) =
      (∫ v in Strip.J g l ×ˢ Strip.band g, secondTerm g h l v) +
      2*Large.gap g*(∫ v in Strip.J g l ×ˢ Strip.band g, incoming g h l v) -
      2*(l:ℝ)*(∫ v in Strip.band g ×ˢ Strip.band g, incoming g h l v) +
      2*(l:ℝ)*Large.gap g^2*((σ l:ℝ)-q g) := by
  have hh := c.blocks.meas
  have hw : (∫ v in Strip.band g ×ˢ Strip.band g, incoming g h l v) =
      ∫ v in Strip.J g l ×ˢ Strip.band g, outX g h v :=
    boxes hh measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
  have hc : 2*(l:ℝ)*Large.gap g^2*((σ l:ℝ)-q g) =
      (∫ _ in Strip.J g l ×ˢ Strip.band g, 2*(l:ℝ)*Large.gap g) := by
    rw [setIntegral_const,smul_eq_mul,Tree.vprod,band_mass a.term.sel,
      massIoo (child_gap a c.blocks).1.le]
    unfold Large.gap q
    ring
  have h₁ := (secondTerm_bd g l hh).int
  have h₂ := (incoming_bd g l hh).int.const_mul (2*Large.gap g)
  have h₃ := (outX_bd g hh).int.const_mul (2*(l:ℝ))
  erw [hw,hc,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁.integrableOn h₂.integrableOn,
    ← integral_sub (h₁.add h₂).integrableOn h₃.integrableOn,
    ← integral_add ((h₁.add h₂).sub h₃).integrableOn (integrable_const _)]
  apply setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [(strip_pairs a b c).2.2.2.1] with v hv h
  simp only [Pi.sub_apply,Pi.add_apply,secondPart,secondTerm,hv h.1 h.2]
  unfold incoming prev
  ring

#print axioms first_charge
#print axioms second_charge
end Colouring.Continuum.Residual.Mark
