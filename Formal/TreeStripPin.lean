module

public import StrictResetCap

@[expose] public section


/-! A09. Support restrictions in the original coordinates and unchanged
values on the residual cube. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Prefix

theorem lower_pin (b : Prefix f g h l p) (a : Endpoint f g e X s m) :
    ∀ᵐ v : T, v.1 < lowerCut g → σ (firstLow f) < v.2.1 → h v ≠ true := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.idle,mp.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with v hv hn hx hi hb
  rw [hv (.inl (fun h => hx.not_gt h.1))] at hb
  have hj : v.2.2 < 1 := lt_of_le_of_ne v.2.2.2.2 hn
  have h₁ : v.2.1 ≤ upperTrace g v.1 :=
    (threshold_of_bit a.flat.alt hb).trans (threshold_le_upperTrace _ _ hj)
  have h₂ : upperTrace g v.1 ≤ σ (lowerCut (flipOuter g)) := a.flat.cap v.1 hx
  exact hi.not_ge (h₁.trans (h₂.trans (unitInterval.symm_le_symm.mpr a.firstLow_term.leR)))

theorem upper_pin (b : Prefix f g h l p) (a : Endpoint f g e X s m) :
    ∀ᵐ v:T, σ l < v.1 → lowerCut g < v.2.1 → v.2.1 < σ l → lowerCut g < v.2.2 → h v = true := by
  have he : (l:ℝ) ≤ lowerCut (flipOuter g) := b.flat.trans a.firstLow_term.leR
  have hg : lowerCut g < σ l := show (lowerCut g:ℝ) < 1-(l:ℝ) from by
    linarith only [a.flat.gap,he]
  filter_upwards [b.cube] with v hv hx hi hi' hj
  by_contra hb
  exact hi'.not_gt ((hv (hg.trans hx) hi hj (.inl hx)).mp hb).1

theorem residual (b : Prefix f g h l p) :
    ∀ᵐ v:T, v.1 < σ l → v.2.1 < σ l → v.2.2 < σ l → h v = g v := by
  filter_upwards [b.idle] with v hv hx hi hj
  apply hv
  exact .inl (fun h => h.2.2.elim hx.not_gt (Or.rec hi.not_gt hj.not_gt))

#print axioms upper_pin
#print axioms lower_pin
#print axioms residual
end Prefix
end Colouring.Continuum.Strip
