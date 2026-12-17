module

public import TreeWeightedGeometry

@[expose] public section


/-! W15. Localize the positive central charge to the actual terminal
rectangle. In particular its lower boundary is L, not the cut q. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}


def data (f : Rule) (c L M : I) (P : ℝ) : Top where
  a := 1
  c := c
  q := q f
  t := t f
  b := 1-M
  x := (L:ℝ)-q f
  A := total f
  B := total (flipOuter f)
  P := P
  clip := clip f L
  low := ∫ x in Ioo (lowerCut f) L, inverseTrace f x
  full := ∫ x in Ioi (lowerCut f), inverseTrace f x
  Z := ∫ x in Ioo (lowerCut f) L, tailWidth f x
  Y := ∫ x in Ioo (lowerCut f) L,
    tailWidth f x*((c:ℝ)+(1-M)-inverseTrace f x)

lemma length (x : I) : volume.real (Ioi x) = 1-(x:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)]

namespace TerminalData
variable (h : TerminalData f c L M P)
include h

theorem central : upperProduct c f = (data f c L M P).central := by
  let G := fun x => inverseTrace f x-((c:ℝ)+(1-M))
  have he : upperProduct c f = ∫ x in Ioi L, (1-(M:ℝ))*G x := by
    rw [upperProduct,← top_layer h.alt c,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [h.section_sign] with x hx
    have hg : (∫ y, max (inverseTrace f x + inverseTrace (flipOuter f) y - 1 - c) 0) =
        ∫ y, (Ioi M).indicator (fun _ => (Ioi L).indicator G x) y := by
      apply integral_congr_ae
      filter_upwards [hx,volume.ae_ne (1:I)] with y hy hn
      rcases lt_or_ge M y with h₁|h₁
      · rw [indicator_of_mem (show y∈Ioi M from h₁)]
        rcases lt_or_ge L x with h₂|h₂
        · rw [indicator_of_mem (show x∈Ioi L from h₂),
            max_eq_left (by linarith only [hy.2.1 (hy.1.mpr ⟨h₂,h₁⟩)]),
            h.inverse_dual h₁ (lt_of_le_of_ne y.2.2 hn)]
          unfold G;ring
        have hn' := hy.2.2 (fun he => h₂.not_gt (hy.1.mp he).1)
        rw [max_eq_right (by linarith only [hn']),indicator_of_notMem (show x∉Ioi L from h₂.not_gt)]
      have hn' := hy.2.2 (fun he => h₁.not_gt (hy.1.mp he).2)
      rw [max_eq_right (by linarith only [hn']),indicator_of_notMem (show y∉Ioi M from h₁.not_gt)]
    rw [hg,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,length]
    by_cases h : x∈Ioi L <;> simp [h]
  rw [he,integral_const_mul]
  unfold G
  rw [integral_sub (inverse_integrable f).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,length,Top.central]
  simp only [data,Top.v,split_tail (inverse_integrable f) h.left]
  ring

lemma low_layer : (data f c L M P).low =
    (data f c L M P).q * (data f c L M P).x-(data f c L M P).clip := by
  apply layer h.alt h.left
  exact h.bounds.mono fun _ hx hi => (hx.1 hi).trans (by linarith only [h.room])

lemma full_eq : (data f c L M P).full =
    (data f c L M P).q*(data f c L M P).v-(data f c L M P).A+(data f c L M P).Z :=
  full_layer h.alt h.left (h.bounds.mono fun _ hx hi => (hx.2 hi).2)

#print axioms central
#print axioms low_layer
#print axioms full_eq
end TerminalData
end Colouring.Continuum.WeightedLayer
