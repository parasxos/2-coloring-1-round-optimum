module

public import StrictP2
public import TreeCollapseLow

@[expose] public section


/-!
E04 and E06. The separated pair is impossible on the low side of
the crossing. The support implication also holds at other prices.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal

variable {f : Rule} {w : I} {τ : ℝ}

lemma incoming_of_one (ha : Alternating f) {b a z : I} (hb : f (b,a,z) = true) :
    1-(b:ℝ) ≤ (inDeg f (a,z):ℝ) := by
  have sub : Ioi b ⊆ {y | f (y,a,z) = true} := fun y hy =>
    Bool.le_iff_imp.mp (ha (le_of_lt hy) le_rfl le_rfl) hb
  have he := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Ioi b),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr b.2.2)] at he
  exact he

theorem separated_support (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true → incident f p < τ) (w : I) :
    ∀ᵐ p : Tree.Quad, p ∈ separated f w → 1-(p.1:ℝ) + wL f p.2.2.2 < τ := by
  have mp : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae hr] with p hp
  intro l
  rcases p with ⟨b,a,z,x⟩
  have hz : (0:I) < z := lt_of_le_of_lt w.2.1 l.2.2.2.1
  have hi := incoming_of_one ha (show f (b,a,z) = true from l.1.1)
  have ho : wL f x ≤ (outDeg f (z,x):ℝ) := Collapse.wL_below hf ha hz x
  exact (add_le_add hi ho).trans_lt (hp l.1.2)

lemma P₂_zero_of (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true → incident f p < τ)
    (hl : ∀ᵐ b, b < w → τ-1+(w:ℝ) ≤ wL f b) : P₂ f w = 0 := by
  have mp : MeasurePreserving (fun p : Tree.Quad => p.2.2.2) volume volume :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have he : separated f w =ᵐ[volume] ∅ := by
    filter_upwards [separated_support hf ha hr w,mp.quasiMeasurePreserving.ae hl,
      mp.quasiMeasurePreserving.ae (volume.ae_ne w)] with p hp hu hn
    refine iff_of_false ?_ (notMem_empty _)
    intro l
    have e : p.2.2.2 < w := lt_of_le_of_ne l.2.2.2.2 hn
    have hb : (p.1:ℝ) ≤ w := l.2.1
    have h : τ-1+(w:ℝ) ≤ wL f p.2.2.2 := hu e
    linarith only [h,hb,hp l]
  exact (measureReal_congr he).trans measureReal_empty

theorem P₂_zero (h : Selected f) (hw : w ≤ lowerCut f)
    (hR : ∀ᵐ b, b < w → (upperTrace f b:ℝ) ≤ 1-(w:ℝ)) : P₂ f w = 0 := by
  refine P₂_zero_of h.meas h.alt (h.response.mono (fun _ hx => hx.mp)) ?_
  filter_upwards [weight_bounds h.meas h.alt h.min,hR] with b hb hr
  intro l
  rw [hb.2 (l.trans_le hw)]
  linarith only [hr l]

#print axioms P₂_zero
end Colouring.Continuum.Removal
