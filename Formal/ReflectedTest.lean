module

public import SharpMarked
public import RawQuadratic

@[expose] public section


open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

theorem Onset.test {f : Rule} {τ : ℝ} (a : Onset τ f) {s : I} (hs : (s:ℝ) = 1-τ)
    (hhigh : ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true)
    (b : I → ℝ) (hb : Measurable b) (hB : ∃ B, ∀ i, |b i| ≤ B) (h₀ : ∀ i, s ≤ i → b i = 0) :
    let z := ∫ i,b i
    let A := ∫ i,b i*(1-(upperTrace f (reflectLow s i):ℝ))
    let C := ∫ i,b i*(1-(upperTrace (flipOuter f) i:ℝ))
    τ*z*(A+C)-A*C ≤ τ*z^2 := by
  obtain ⟨hg,hm,hj,_,h₃,hp⟩ := reflected_law a hs hhigh
  have he : τ*(M (event (reflected f s))-1/3)-J (event (reflected f s)) = 8*gamma*τ^4 := by
    rw [hm,hj]; exact a.contact.1
  exact marked_quadratic a.pos hg he h₃ (reflected_product_zero a hs hhigh)
    ((upperTrace_mono a.alt).measurable.comp (reflectLow_meas s))
    (upperTrace_mono (flipOuter_alt a.alt)).measurable hp b hb hB h₀

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.test
