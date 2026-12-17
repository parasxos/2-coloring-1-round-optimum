module

public import TreeWeightedProduct
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}


private lemma slice_below {F:I→ℝ} {a b:I} (hi:Integrable F volume) (h:a≤b) :
    (∫ x in Iio b,F x)=(∫ x in Iio a,F x)+(∫ x in Ioo a b,F x) := by
  have he : Iio b =ᵐ[volume] Iio a ∪ Ioo a b := by
    filter_upwards [volume.ae_ne a] with x hx
    exact ⟨fun hb => (hx.lt_or_gt).imp_right (fun h => ⟨h,hb⟩),
      fun hu => hu.elim (fun h' => lt_of_lt_of_le h' h) And.right⟩
  have hd : Disjoint (Iio a) (Ioo a b) := disjoint_left.mpr fun _ h h' => h'.1.not_gt h
  rw [Measure.restrict_congr_set he,setIntegral_union hd measurableSet_Ioo hi.integrableOn hi.integrableOn]

def clippedTail (f:Rule) (x:I) := min (plateauLength f) (tailWidth f x)

lemma clipped_int (ha:Alternating f) : Integrable (clippedTail f) volume :=
  (integrable_const _).inf (tailWidth_int ha)

lemma clipped_inverse (ha:Alternating f) :
    (∫ y in Ioi (plateauRank f),inverseTrace f y)=∫ z in Iio (upperRank f),clippedTail f z := by
  have he : (∫ y in Ioi (plateauRank f),inverseTrace f y) =
      ∫ y in Ioi (plateauRank f),min (upperRank f:ℝ) (inverseTrace f y) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (1:I))] with y hy
    exact (min_eq_right (le_upper_cut (lt_of_le_of_ne y.2.2 hy))).symm
  rw [he,short_layer ha]
  apply integral_congr_ae
  filter_upwards with z
  change 1-max (plateauCut f) (upperTrace f z:ℝ)=min (1-plateauCut f) (1-(upperTrace f z:ℝ))
  rcases le_total (plateauCut f) (upperTrace f z:ℝ) with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
  rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]

lemma clipped_sum (ha:Alternating f) (hl:q f ≤ upperCut f) :
    (∫ y in Ioi (plateauRank f),inverseTrace f y)≤
      q f*plateauLength f+(∫ x in Ioo (lowerCut f) (upperRank f),clippedTail f x) := by
  rw [clipped_inverse ha,slice_below (clipped_int ha) (show lowerCut f ≤ upperRank f from hl)]
  refine add_le_add_left ?_ _
  have he : q f*plateauLength f=∫ _ in Iio (lowerCut f),plateauLength f := by
    rw [setIntegral_const,smul_eq_mul,massIio]
    rfl
  rw [he]
  exact integral_mono (clipped_int ha).integrableOn (integrable_const _) fun _ => min_le_left _ _

private lemma cell (f:Rule) (r:I) (x:I) (z:ℝ) :
    z*clippedTail f x-inverseCost r f x ≤
      plateauLength f*(max (z-(q f-r)) 0+exc f x) := by
  have h₀ : 0≤plateauLength f := sub_nonneg.mpr (plateauCut_box f).2
  have h₁ : 0≤clippedTail f x := le_min h₀ (tailWidth_box _ _).1
  have hb : 0≤exc f x := measureReal_nonneg
  have hk : z-max (inverseTrace f x-r) 0 ≤ max (z-(q f-r)) 0+exc f x := by
    have hu : q f ≤ inverseTrace f x + exc f x := lower_exc f x
    linarith only [hu,le_max_left (inverseTrace f x-r) 0,le_max_left (z-(q f-r)) 0]
  have he := mul_le_mul_of_nonneg_left hk h₁
  have hd := mul_le_mul_of_nonneg_right (show clippedTail f x ≤ tailWidth f x from min_le_right _ _)
    (le_max_right (inverseTrace f x-r) 0)
  have hc := mul_le_mul_of_nonneg_right (show clippedTail f x ≤ plateauLength f from min_le_left _ _)
    (add_nonneg (le_max_right (z-(q f-r)) 0) hb)
  unfold inverseCost
  linarith only [he,hd,hc]

lemma tail_estimate (ha:Alternating f) (hl:q f ≤ upperCut f) (r:I) (z:ℝ) (hz:0≤z) :
    z*(∫ y in Ioi (plateauRank f),inverseTrace f y)-upperLoss r f ≤
      z*(q f*plateauLength f)+plateauLength f*
        (max (z-(q f-r)) 0*(upperCut f-q f)+total f) := by
  have hu : lowerCut f ≤ upperRank f := hl
  have he : ∀ᵐ x:I,upperRank f<x → upperTrace f x=1 :=
    Eventually.of_forall fun _ h => upper_after_cut ha h
  let V := Ioo (lowerCut f) (upperRank f)
  have hx : (∫ x in V,exc f x)≤total f := by
    rw [←exc_total ha]
    exact setIntegral_mono_set (exc_int f).integrableOn
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun _ h => h.1)
  have hm : (∫ x in V,z*clippedTail f x-inverseCost r f x) ≤
      ∫ x in V,plateauLength f*(max (z-(q f-r)) 0+exc f x) :=
    integral_mono (((clipped_int ha).integrableOn.const_mul z).sub (inverseCost_int ha r).integrableOn)
      (((integrable_const _).add (exc_int f).integrableOn).const_mul _) (fun x => cell f r x z)
  erw [integral_sub ((clipped_int ha).integrableOn.const_mul z) (inverseCost_int ha r).integrableOn,
    integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) (exc_int f).integrableOn,
    setIntegral_const,smul_eq_mul,massIoo hu] at hm
  have hh := mul_le_mul_of_nonneg_left hx (show 0≤plateauLength f from sub_nonneg.mpr (plateauCut_box f).2)
  rw [cost_local he r]
  change z*(∫ y in Ioi (plateauRank f),inverseTrace f y)-(∫ x in V,inverseCost r f x) ≤
    z*(q f*plateauLength f)+plateauLength f*(max (z-(q f-r)) 0*((upperRank f:ℝ)-lowerCut f)+total f)
  have hs : (∫ y in Ioi (plateauRank f),inverseTrace f y) ≤
      q f*plateauLength f+(∫ x in V,clippedTail f x) := clipped_sum ha hl
  linarith only [hm,hh,mul_le_mul_of_nonneg_left hs hz]

#print axioms tail_estimate
end Colouring.Continuum.WeightedLayer
