module

public import StrictResponse
public import SharpBorder

@[expose] public section


/-! M08. The lower bound on both degrees is pointwise. Only the
response implication is an almost-everywhere statement. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

theorem peak_cost {f : Rule} (ha : Alternating f) {x b y : I}
    (hx : x ≤ b) (hy : y ≤ b) (h : f (x,b,y) = true) :
    2 - (x:ℝ) - y ≤ incident f (x,b,y) := by
  have lp : Ioi x ⊆ {z | prior f (x,b,y) z = true} :=
    fun z hz => Bool.le_iff_imp.mp (ha (le_of_lt hz) hx hy) h
  have rp : Ioi y ⊆ {z | after f (x,b,y) z = true} :=
    fun z hz => Bool.le_iff_imp.mp (ha hx hy (le_of_lt hz)) h
  have l := measureReal_mono (μ := volume) lp
  have r := measureReal_mono (μ := volume) rp
  rw [measureReal_def volume (Ioi x),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at l
  rw [measureReal_def volume (Ioi y),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2)] at r
  change 1-(x:ℝ) ≤ (mass (prior f (x,b,y)):ℝ) at l
  change 1-(y:ℝ) ≤ (mass (after f (x,b,y)):ℝ) at r
  unfold incident
  linarith

theorem peak_exclusion {f : Rule} (ha : Alternating f) {τ : ℝ}
    (hr : ∀ᵐ p : T, f p = true → incident f p < τ) :
    ∀ᵐ p : T, p.1 ≤ p.2.1 → p.2.2 ≤ p.2.1 → (p.1:ℝ) + p.2.2 ≤ 2-τ → f p = false := by
  filter_upwards [hr] with p hp
  intro hx hy h
  cases e : f p
  · rfl
  · have hh := peak_cost ha hx hy e
    have hg := hp e
    change 2-(p.1:ℝ)-p.2.2 ≤ incident f p at hh
    linarith

end Colouring.Continuum
#print axioms Colouring.Continuum.peak_exclusion
