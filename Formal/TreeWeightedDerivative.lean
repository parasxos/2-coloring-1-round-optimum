module

public import TreeCollapseSlots
public import TreeVariation

@[expose] public section


/-! W06. A product rule for finitely many bounded signed density
factors. The same test function may occur at several ranks. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open Colouring.Tree
open Collapse (Bounded)

structure ProductLaw {X : Type} [MeasureSpace X] (g : ℝ → X → ℝ) (D : X → ℝ) : Prop where
  bd : ∀ t, Bounded (g t)
  initial : ∀ x, g 0 x = 1
  rate : Bounded D
  diff : ∀ {F : X → ℝ}, Bounded F →
    HasDerivAt (fun t => ∫ x, g t x*F x) (∫ x, D x*F x) 0

namespace ProductLaw
variable {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
  {g : ℝ → X → ℝ} {D h : X → ℝ}

theorem one (hh : Bounded h) : ProductLaw (fun t x => 1+t*h x) h := by
  refine ⟨fun t => (Bounded.const _).add ((Bounded.const _).mul hh),fun x => by ring,hh,?_⟩
  intro F hF
  have he (t : ℝ) : (∫ x, (1+t*h x)*F x) = (∫ x, F x)+t*(∫ x, h x*F x) := by
    rw [← integral_const_mul,← integral_add hF.int ((hh.mul hF).int.const_mul _)]
    apply integral_congr_ae;filter_upwards with x;ring
  simp_rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (∫ x, h x*F x)).const_add (∫ x,F x))

theorem prepend (hh : Bounded h) (a : ProductLaw g D) :
    ProductLaw (fun t x => (1+t*h x)*g t x) (fun x => h x + D x) := by
  refine ⟨fun t => ((one hh).bd t).mul (a.bd t),fun x => by rw [a.initial];ring,hh.add a.rate,?_⟩
  intro F hF
  have he (t : ℝ) : (∫ x, (1+t*h x)*g t x*F x) =
      (∫ x, g t x*F x)+t*(∫ x, g t x*(h x*F x)) := by
    rw [← integral_const_mul,← integral_add ((a.bd t).mul hF).int
      (((a.bd t).mul (hh.mul hF)).int.const_mul _)]
    apply integral_congr_ae;filter_upwards with x;ring
  have hl := (a.diff hF).add ((hasDerivAt_id' (0:ℝ)).mul (a.diff (hh.mul hF)))
  have hd : (∫ x, (h x+D x)*F x) = (∫ x,D x*F x)+(∫ x,h x*F x) := by
    rw [← integral_add (a.rate.mul hF).int (hh.mul hF).int]
    apply integral_congr_ae;filter_upwards with x;ring
  simp_rw [he,hd]
  simpa only [a.initial,one_mul,zero_mul,add_zero] using! hl

end ProductLaw

variable {g : I → ℝ}

theorem four_deriv (hg : Bounded g) :
    ProductLaw (fun t x => power₄ (weight g t) (order4 x)) (oneSlot g) := by
  have hb (i : Fin 4) : Bounded (fun x : Q => g (x i)) := hg.comp (measurable_pi_apply i)
  have he : oneSlot g = fun x : Q => g (x 0)+(g (x 1)+(g (x 2)+g (x 3))) := by
    funext x;unfold oneSlot;ring
  rw [he]
  exact ProductLaw.prepend (hb 0) (ProductLaw.prepend (hb 1)
    (ProductLaw.prepend (hb 2) (ProductLaw.one (hb 3))))

#print axioms four_deriv
end Colouring.Continuum.WeightedLayer
