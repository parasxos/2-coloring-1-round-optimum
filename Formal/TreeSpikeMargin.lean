module

public import TreeSpikeFloor

@[expose] public section


/-! A06. Both relevant floors exclude the second ordered alternative
uniformly on some right neighborhood of the common low endpoint. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

def SpikeExclusion (g : Rule) (r : I) := ∀ᵐ p : I×I,
  lowerCut (flipOuter g) < p.1 → p.1 < lowerCut g → q g+0.008 < (p.2:ℝ) →
  0 < (outDeg g p:ℝ) → (outDeg g p:ℝ) ≤ t g+0.008 → (r:ℝ) < 1-(inDeg g p:ℝ)

namespace Endpoint
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

private theorem excluded (hB : 0 < area (flipOuter f)) {l d : ℝ} (hl : l ≤ (firstLow f:ℝ))
    (hh : (firstLow f:ℝ)*(t f+0.008-firstLow f) < l*(t f+0.008-d))
    (hf : ∀ᵐ p : I×I, lowerCut (flipOuter g) < p.1 → p.1 < lowerCut g →
      q g+0.008 < (p.2:ℝ) → (firstLow f:ℝ) ≤ (outDeg g p:ℝ) →
      (outDeg g p:ℝ) ≤ t g+0.008 →
      l*((outDeg g p:ℝ)-d) ≤ (1-(inDeg g p:ℝ))*((outDeg g p:ℝ)-(firstLow f:ℝ))) :
    ∃ r : I, firstLow f < r ∧ r < lowerCut (flipOuter f) ∧ SpikeExclusion g r := by
  have ht : (firstLow f:ℝ) < t f := a.firstLow_lt hB
  have hp : 0 < t f+0.008-firstLow f := by linarith only [ht]
  have hw := lt_min ht ((lt_div_iff₀ hp).mpr hh)
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  obtain ⟨ht',h₀⟩ := lt_min_iff.mp hr'
  have he := (lt_div_iff₀ hp).mp h₀
  let R : I := ⟨r,(firstLow f).2.1.trans hr.le,ht'.le.trans (lowerCut _).2.2⟩
  refine ⟨R,hr,ht',?_⟩
  filter_upwards [hf,a.spike_charge,full_implies_zero a.term.sel.meas a.term.sel.min]
    with p hf' hc hw' l₁ l₂ l₃ hy hy'
  have hn : 0 < 1-(inDeg g p:ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (inDeg g p).2.2 fun he' => hy.ne' (hw'.1 he'))
  have hy₀ : (firstLow f:ℝ) ≤ (outDeg g p:ℝ) := by
    have hu : 0 ≤ Hessian.charge g p.1 p.2 := integral_nonneg fun z =>
      mul_nonneg (bits_bounds _ _).1 (outDeg g _).2.1
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans (hc l₂)) hn)
  have hu := hf' l₁ l₂ l₃ hy₀ hy'
  rw [a.t_eq] at hy'
  change r < _
  by_contra! h
  linarith only [he,hu,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy₀),
    mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr (hl.trans hr.le))]

theorem exclude_wide (hB : 0 < area (flipOuter f)) (hb : 0.258*t f ≤ bCut f) :
    ∃ r : I, firstLow f < r ∧ r < lowerCut (flipOuter f) ∧ SpikeExclusion g r := by
  refine a.excluded (l:=bCut f) (d:=0) hB a.b_first ?_ ?_
  · have ht := a.trim.1
    have he : 0 < t f+0.008 := by linarith only [ht]
    linarith only [sq_nonneg (2*(firstLow f:ℝ)-(t f+0.008)),
      mul_pos (show 0 < 4*bCut f-(t f+0.008) by linarith only [hb,ht]) he]
  filter_upwards [a.terminal_charge,a.spike_charge] with p hp hc _ h he _ _
  rw [sub_zero]
  have hq : lowerCut g < p.2 := (show q g < (p.2:ℝ) from by linarith only [he])
  exact (hp hq).trans (hc h)

theorem exclude_floor (hB : 0 < area (flipOuter f)) (hf : SpikeFloor f g) :
    ∃ r : I, firstLow f < r ∧ r < lowerCut (flipOuter f) ∧ SpikeExclusion g r := by
  refine a.excluded (l:=spikeTarget f) (d:=spikeTarget f/2) hB (min_le_left _ _) ?_ hf
  unfold spikeTarget
  rcases le_total (firstLow f:ℝ) (0.303*t f) with h|h
  · rw [min_eq_left h]
    linarith only [sq_pos_of_pos (show 0 < (firstLow f:ℝ) from a.firstLow_flat.pos)]
  rw [min_eq_right h]
  have ht := a.trim.1
  linarith only [sq_nonneg (2*(firstLow f:ℝ)-(t f+0.008)),ht,
    mul_le_mul_of_nonneg_right ht.le (tpos a.active.sel).le]

#print axioms exclude_wide
#print axioms exclude_floor
end Endpoint
end Colouring.Continuum
