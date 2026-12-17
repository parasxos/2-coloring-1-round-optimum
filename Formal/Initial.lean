module

public import StrictTerminal

@[expose] public section


/-! P12. Constant sections in every input position of the initial class. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

structure Initial (f : Rule) (s : I) : Prop where
  sel : Selected f
  pos : 0 < s
  low : s ≤ lowerCut (flipOuter f)
  flat : ∀ᵐ i, i<s → upperTrace f i = lowerCut f ∧ upperTrace (flipOuter f) i = lowerCut (flipOuter f)
  bitL : ∀ᵐ p:T, p.1<s → (f p = true ↔ p.2.1 < lowerTrace f p.2.2)
  bitR : ∀ᵐ p:T, p.2.2<s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1)
  bitC : ∀ᵐ p:T, p.2.1<s → (f p = true ↔ 0 < threshold f (p.1,p.2.2))

end Colouring.Continuum
