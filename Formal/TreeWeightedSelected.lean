module

public import TreeTransportFinal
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

theorem select_row (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) (hp:0<r) :
    ∀ᵐ i:I,i<lowerCut f → Action.row (selected f) i=tailWidth f i := by
  have he := hs.out_positive_le
  have h₀ := ae_before (show ∀ᵐ v:T,_ from hs)
  filter_upwards [ae_fwd he,ae_rev he,ae_fwd h₀] with i hi hj hr hu
  rw [tailWidth,←outBand_zero ha]
  apply measureReal_congr
  filter_upwards [hi,hr] with y hy hw
  change (inDeg f (i,y):ℝ)=1 ↔ (outDeg f (i,y):ℝ)=0
  constructor
  · intro hn
    by_contra ht
    have hh := hy ht
    linarith only [hn,hh,show 0<(r:ℝ) from hp]
  intro hd
  have hg : {z|f (z,i,y)=true}=ᵐ[volume] univ := by
    filter_upwards [hj,hw,volume.ae_ne (0:I)] with z hz hs hn
    have hne : (outDeg f (z,i):ℝ)≠0 := fun h =>
      hu.not_ge ((lowerCut_le_upperTrace f (lt_of_le_of_ne z.2.1 hn.symm)).trans
        (le_of_outDeg_zero ha h))
    refine iff_of_true (hs.mpr ?_) (mem_univ _)
    change (inDeg f (z,i):ℝ)+outDeg f (i,y)≤_
    rw [hd,add_zero]
    exact hz hne
  change volume.real {z|f (z,i,y)=true}=1
  rw [measureReal_congr hg,probReal_univ]

theorem selected_total (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) (hp:0<r) :
    total f=q f*(1-q f)-volume.real (selected f) := by
  have hm := selected_meas hf
  have hu : volume.real (selected f)=∫ i,Action.row (selected f) i := by
    rw [←integral_indicator_one hm,Measure.volume_eq_prod,integral_prod _ (Action.one_int hm)]
    apply integral_congr_ae
    filter_upwards with i
    change (∫ y,{y|(i,y)∈selected f}.indicator (1:I→ℝ) y)=_
    erw [integral_indicator_one (hm.preimage (measurable_const.prodMk measurable_id))]
    rfl
  have he : (∫ i in Ioi (lowerCut f),Action.row (selected f) i)=0 := by
    exact integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun _ h => inactive ha h))
  have ht : (∫ _ in Iio (lowerCut f),1-q f)=q f*(1-q f) := by
    rw [setIntegral_const,smul_eq_mul,massIio]
    rfl
  rw [hu,split_cut (bounded_row hm).int (lowerCut f),he,add_zero,
    setIntegral_congr_ae measurableSet_Iio (select_row ha hs hp),
    ←ht,←integral_sub (integrable_const _) (tailWidth_int ha).integrableOn]
  apply integral_congr_ae
  filter_upwards with i
  unfold rise tailWidth
  ring

theorem exc_total (ha:Alternating f) :
    (∫ x in Ioi (lowerCut f),exc f x)=total f := by
  let S := {p : I × I | p.1 < upperTrace f p.2}
  have ms : MeasurableSet S := measurableSet_lt measurable_fst
    ((upperTrace_mono ha).measurable.comp measurable_snd)
  let g := S.indicator (1:I × I → ℝ)
  let R := Ioi (lowerCut f)
  let L := Iio (lowerCut f)
  have ig : Integrable g ((volume.restrict R).prod (volume.restrict L)) :=
    (integrable_const 1).indicator ms
  have e (x : I) : exc f x = ∫ y in L, g (x,y) := by
    let V := {y | x < upperTrace f y}
    have mv : MeasurableSet V := measurableSet_lt measurable_const (upperTrace_mono ha).measurable
    change volume.real (L ∩ V) = ∫ y in L, V.indicator (1:I → ℝ) y
    rw [integral_indicator_one mv,measureReal_def,measureReal_def,Measure.restrict_apply mv,inter_comm]
  simp_rw [e]
  rw [integral_integral_swap (f:=fun x y => g (x,y)) ig]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:I))] with y hy
  change (∫ x in R,(Iio (upperTrace f y)).indicator (1:I → ℝ) x)=rise f y
  have eq : Iio (upperTrace f y) ∩ R = Ioo (lowerCut f) (upperTrace f y) := inter_comm _ _
  rw [integral_indicator_one measurableSet_Iio,measureReal_def,Measure.restrict_apply measurableSet_Iio,
    eq,←measureReal_def,massIoo (lowerCut_le_upperTrace _ (lt_of_le_of_ne y.2.1 hy.symm))]
  rfl

theorem selected_area (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) (hp:0<r) :
    (∫ x in Ioi (lowerCut f),exc f x)=q f*(1-q f)-volume.real (selected f) :=
  (exc_total ha).trans (selected_total hf ha hs hp)

#print axioms selected_area
end Colouring.Continuum.WeightedLayer
