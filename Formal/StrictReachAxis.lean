module

public import StrictCornerFinal
public import TreeWeightedPairData

@[expose] public section


/-! W13. The opposite trace bounds all incoming prices on low columns. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
open Hessian (N D W)
open Collapse (Bounded)
variable {f : Rule} {r i j x y : I} {ρ π d : ℝ}


lemma spectator_lb (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    ∀ᵐ p:I×I,p.2<lowerCut f → tailWidth f p.2≤D f p.1 p.2 := by
  filter_upwards [hs.out_positive_le,ae_after hs,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))] with p hp hv hn hy
  have he : (outDeg f p:ℝ)≠0 := fun h =>
    hy.not_ge ((lowerCut_le_upperTrace f (lt_of_le_of_ne p.1.2.1 hn.symm)).trans
      (le_of_outDeg_zero ha h))
  rw [tailWidth,←ResetData.length]
  apply len_ae
  filter_upwards [hv] with z hz h'
  apply hz.mpr
  change (inDeg f p:ℝ)+outDeg f (p.2,z)≤_
  erw [after_zero_above ha h' 0,add_zero]
  exact hp he

theorem bottom_required (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    ∀ᵐ v:T,v.1<lowerCut (flipOuter f) → v.2.2<lowerCut f → f v=true →
      1+(r:ℝ)-q f-t f≤rise (flipOuter f) v.1+rise f v.2.2 := by
  have mp : MeasurePreserving (Prod.swap:I×I→I×I) volume volume :=
    Measure.measurePreserving_swap
  filter_upwards [Residual.Arms.at_first (mp.quasiMeasurePreserving.ae (spectator_lb (flipOuter_alt ha) hs.flip)),
    measurePreserving_snd.quasiMeasurePreserving.ae (spectator_lb ha hs),
    show ∀ᵐ v:T,_ from hs] with v hv hw he hx hy hf
  have h₁ : 1-(upperTrace (flipOuter f) v.1:ℝ)≤N f v.1 v.2.1 := hv hx
  have h₂ : 1-(upperTrace f v.2.2:ℝ)≤D f v.2.1 v.2.2 := hw hy
  have h₃ : N f v.1 v.2.1+D f v.2.1 v.2.2≤1-(r:ℝ) := he.mp hf
  unfold rise t
  linarith only [h₁,h₂,h₃]

lemma axis_cap (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hρ:0<ρ) (hr:∀ᵐ x:I,x<lowerCut f → rise f x≤1+(r:ℝ)-q f-t f-ρ) :
    ∀ᵐ p:I×I,p.2<lowerCut f →
      N f p.1 p.2 ≤ 1-t f+total (flipOuter f)/ρ := by
  filter_upwards [ae_before (bottom_required ha hs),
    measurePreserving_snd.quasiMeasurePreserving.ae hr] with p hp hh hy
  let S := ResetData.inc f p.1 p.2
  let T := Iio (lowerCut (flipOuter f))
  have hm := ResetData.inc_meas hf p.1 p.2
  have ht : MeasurableSet T := measurableSet_Iio
  have h₁ : (∫ _ in S∩T,ρ)≤∫ x in S∩T,rise (flipOuter f) x := by
    refine setIntegral_mono_on_ae (integrable_const _) (rise_int (flipOuter_alt ha)).integrableOn
      (hm.inter ht) ?_
    filter_upwards [hp] with x hx hx'
    linarith only [hh hy,hx hx'.2 hy hx'.1]
  have h₂ : (∫ x in S∩T,rise (flipOuter f) x) ≤ total (flipOuter f) :=
    setIntegral_mono_set (rise_int (flipOuter_alt ha)).integrableOn
      (by filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:I))] with x hx
          exact rise_pos _ (lt_of_le_of_ne x.2.1 hx.symm))
      (Eventually.of_forall fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul] at h₁
  have h₃ := (le_div_iff₀ hρ).mpr (h₁.trans h₂)
  have he : volume.real S≤volume.real Tᶜ+volume.real (S∩T) :=
    (measureReal_mono (show S⊆Tᶜ ∪ S∩T from fun z hz => by
      by_cases h:z∈T
      · exact .inr ⟨hz,h⟩
      exact .inl h)).trans (measureReal_union_le ..)
  rw [measureReal_compl ht,probReal_univ,show volume.real T=t f from massIio _] at he
  exact he.trans (add_le_add le_rfl h₃)

#print axioms axis_cap


end Colouring.Continuum.WeightedLayer
