module

public import TreeWeightedPairRows
public import StrictCornerPrice

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

open PairStep
variable {U V S : Set I}

include a b c
set_option maxHeartbeats 650000 in
theorem pair_trial (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hu:MeasurableSet U) (hv:MeasurableSet V) (hs:MeasurableSet S)
    (hS:S=∅ ∨ S=Strip.band g) :
    let k:=residual g l
    let L:=Strip.L g l
    ∀ᵐ v:Pair,(inDeg k v:ℝ)≠1 → (lowerCut k<v.2 ∨ (V=univ ∧ S=∅)) →
    (1-(r:ℝ))*(volume.real U+volume.real V)-volume.real U*volume.real V-
      (∫ x in U,(inDeg k (x,v.1):ℝ))-(∫ x in V,(outDeg k (v.2,x):ℝ))+
      volume.real S*(L*volume.real U+2*q g-1)/L^2 ≤ pairValue k r v := by
  have hq := (child_gap a c.blocks).1
  have hh := c.blocks.meas
  have hf : Measurable (inbound g h l U) := side_meas g l hu MeasurableSet.empty measurable_fst hh
  have hg : Measurable (outbound g h l V S) := side_meas g l hv hs measurable_snd.snd hh
  filter_upwards [ι_ae₂ hq (ordered_gain hh hf hg c.blocks.opt),
    in_rows a b c hr hu,out_rows a b c hr hv hs hS] with v he hi ho hn ht
  obtain ⟨hl,hi⟩ := hi hn
  obtain ⟨hu,ho⟩ := ho hn ht
  rw [PairStep.gain,hl,hu] at he
  rw [← le_sub_iff_add_le',div_le_iff₀ (pow_pos (show 0<Strip.L g l from sub_pos.mpr hq) 2)]
  unfold pairValue
  linarith only [he,hi,ho]

theorem high_test (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    HighTest (residual g l) r := by
  filter_upwards [pair_trial a b c hr MeasurableSet.empty
    (measurableSet_Ioi (a:=lowerCut (flipOuter (residual g l)))) MeasurableSet.empty (.inl rfl),
    rates a b c (regime a b c)] with v he hv hx _ hy _
  have hh := he (fun hn => hx.not_gt (hv.active hn).1) (.inl hy)
  simpa only [measureReal_empty,zero_add,zero_mul,sub_zero,setIntegral_empty,zero_div,
    add_zero,ResetData.length,t,q] using hh

theorem high_reverse (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    HighTest (flipOuter (residual g l)) r := by
  have he := (pair_trial a b c hr (measurableSet_Ioi (a:=lowerCut (residual g l)))
    MeasurableSet.empty MeasurableSet.empty (.inl rfl)).and (rates a b c (regime a b c))
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae he]
    with v hv _ hx _ hy
  have hh := hv.1 (fun hn => hy.not_gt (hv.2.active hn).1) (.inl hx)
  simp only [measureReal_empty,add_zero,mul_zero,sub_zero,setIntegral_empty,zero_div,zero_mul,
    ResetData.length] at hh
  suffices hh' : pairValue (flipOuter (residual g l)) r v=pairValue (residual g l) r v.swap from
    hh'.symm ▸ hh
  rw [pairValue,pairValue,add_comm ((inDeg _ _:I):ℝ),mul_comm ((inDeg _ _:I):ℝ),sub_right_comm]
  rfl

theorem low_test (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    LowTest (residual g l) r (Large.gap g*cRank g l/Strip.L g l^2) := by
  have d:=regime a b c
  have hh := (response a b c d hr).out_positive_le
  filter_upwards [pair_trial a b c hr MeasurableSet.univ MeasurableSet.empty
    (show MeasurableSet (Strip.band g) from measurableSet_Ioo) (.inr rfl),hh]
    with v he hv _ hy hz
  have hn : (inDeg (residual g l) v:ℝ)≠1 := by
    have hc := (show 0<(r:ℝ) from pos_of_mul_pos_right (hr.trans_gt d.phase.pos)
      (show 0≤Strip.L g l from sub_nonneg.mpr (child_gap a c.blocks).1.le))
    linarith only [hv hz.ne',hc]
  have hw := he hn (.inl hy)
  rw [band_mass a.term.sel,probReal_univ,measureReal_empty,add_zero,mul_one,mul_zero,sub_zero,
    setIntegral_univ,setIntegral_empty,sub_zero,mul_one,
    show Strip.L g l+2*q g-1=cRank g l by rw [size_eq,one_price];ring] at hw
  exact hw

theorem low_reverse (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    LowTest (flipOuter (residual g l)) r 0 := by
  have he := (pair_trial a b c hr MeasurableSet.empty MeasurableSet.univ
    MeasurableSet.empty (.inl rfl)).and (rates a b c (regime a b c))
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae he] with v hv hx hy _
  have hn : (inDeg (residual g l) v.swap:ℝ)≠1 := fun hn =>
    hx.not_gt ((hv.2.active hn).1.trans_le (hv.2.active hn).2 |>.trans' hy)
  have hh := hv.1 hn (.inr ⟨rfl,rfl⟩)
  simp only [measureReal_empty,zero_add,zero_mul,sub_zero,setIntegral_empty,zero_div,add_zero,
    setIntegral_univ,probReal_univ,mul_one] at hh
  rw [add_zero,show pairValue (flipOuter (residual g l)) r v=pairValue (residual g l) r v.swap from by
    rw [pairValue,pairValue,add_comm ((inDeg _ _:I):ℝ),mul_comm ((inDeg _ _:I):ℝ),sub_right_comm]
    rfl]
  exact hh

#print axioms high_test
#print axioms high_reverse
#print axioms low_test
#print axioms low_reverse
end Colouring.Continuum.Residual.Arms.Swap
