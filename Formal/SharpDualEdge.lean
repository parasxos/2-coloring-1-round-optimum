module

public import SharpDualLayer
public import SharpEdgeBound

@[expose] public section


/-! P08. Use the same ordered variation at the reflected complement
to bound the original lower trace. No minimum mean is used at the
reflected optimizer. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

lemma dual_optimal (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    Optimal 0 (flipOuter (dualSwap f)) := by
  have he : agreement volume (flipOuter (dualSwap f)) = agreement volume f :=
    (dual_score (flip_meas hf)).1.trans (flip_score hf ha h)
  intro w hw
  have e := h.1 w hw.nullMeasurable
  simp only [point,tilt,zero_mul,he] at e ⊢
  exact e

lemma dual_edge (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f)
    {x : I} (hx : x < lowerCut (flipOuter f)) :
    q f + bCut f - upperArea (flipOuter f)/(q f-bCut f) ≤
      1-(upperTrace (flipOuter f) x:ℝ) := by
  let g := dualSwap f
  let l := flipOuter f
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  have ht : t g = bCut f := by
    change (lowerCut (flipOuter (dualSwap f)):ℝ) = _
    rw [← dualSwap_flip,dualSwap_q hf ha hm]
    rfl
  have hm' : upperCut (flipOuter g) = 1 - t f := by
    unfold g
    rw [← dualSwap_flip,dualSwap_L hf ha hm]
    rfl
  have hg : aCut g = q f := by
    unfold aCut g
    rw [dualSwap_L h.meas h.alt h.min,sub_sub_cancel]
    rfl
  obtain ⟨z,hz,hz',hl⟩ := projection_witness h hn hu hv
  have hh := dualSwap_plateau h.meas h.alt h.min hz hz'.le hl
  have he : (lowerCut (flipOuter g):ℝ) < 1-plateauCut (flipOuter (flipOuter g)) := by
    change t g < 1-plateauCut g
    rw [ht]
    exact sub_lt_sub_left hh _
  have hb := strict_no_projection_gap (flipOuter_meas (dualSwap_meas h.meas))
    (flipOuter_alt (dualSwap_alt h.alt)) (flipOuter_response (dualSwap_response h.meas h.alt h.min)) he
  have hC : shortArea (flipOuter g) (lowerCut (flipOuter g)) =
      t g*(1-t g) - upperArea l := by
    rw [ht]
    unfold g l bCut
    rw [← dualSwap_flip,dual_short_area hf ha hm,sub_sub_cancel]
  have h₀ : t g < aCut g := by rwa [ht,hg]
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  have hy₀ : upperCut (flipOuter g) < (σ y:ℝ) := by
    rw [hm']
    exact sub_lt_sub_left (show (y:ℝ) < t f from hy') _
  have h₁ := basic_edge (dualSwap_meas h.meas) (dualSwap_alt h.alt)
    (dualSwap_response h.meas h.alt h.min) (dual_optimal h.meas h.alt h.min) hb.symm hC h₀ _ hy₀
  change aCut g + t g - upperArea l/(aCut g-t g) ≤ inverseTrace (flipOuter g) (σ y) at h₁
  rw [ht,hg] at h₁
  unfold g at h₁
  rw [← dualSwap_flip] at h₁
  exact h₁.trans (dual_inverse_bound hf ha hm (by rw [unitInterval.symm_symm]; exact hy))

#print axioms dual_edge
end Colouring.Continuum
