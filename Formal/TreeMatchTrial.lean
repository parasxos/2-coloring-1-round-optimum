module

public import TreeMatchRows

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian WeightedLayer PairStep
open Collapse (Bounded bbits bn byOut)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

/-! K08. Filling the incoming action and suppressing the outgoing one
simultaneously turns on the new parent interface. -/

include a b c
theorem patched_trial (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hk:Measurable k) (hg:Guard (residual g l) k)
    (he:WeightedLayer.value k r=WeightedLayer.value (residual g l) r) :
    ∀ᵐ v:Pair,lowerCut (residual g l)<v.2 → 0<D (residual g l) v.1 v.2 →
    1-(r:ℝ)-(∫ x,(inDeg k (x,v.1):ℝ))+Large.gap g*cRank g l/Strip.L g l^2
      ≤ pairValue k r v := by
  let u:=patch g h l k
  have hq := (child_gap a c.blocks).1
  have hh := measurable c.blocks.meas hk g l
  have ho := optimal a b c hr hk hg he
  have hs : MeasurableSet (Strip.band g):=measurableSet_Ioo
  have hf : Measurable (inbound g u l univ) :=
    side_meas g l MeasurableSet.univ MeasurableSet.empty measurable_fst hh
  have hl : Measurable (outbound g u l ∅ (Strip.band g)) :=
    side_meas g l MeasurableSet.empty hs measurable_snd.snd hh
  have d:=regime a b c
  have hm := (response a b c d hr).out_positive_le
  filter_upwards [ι_ae₂ hq (ordered_gain hh hf hl ho),
    updated_in a b c hk hr MeasurableSet.univ,
    updated_out a b c hk hr MeasurableSet.empty hs (.inr rfl),hm] with v hu hi hv hd ht hz
  have hn : (inDeg (residual g l) v:ℝ)≠1 := by
    have hc := (show 0<(r:ℝ) from pos_of_mul_pos_right (hr.trans_gt d.phase.pos)
      (show 0≤Strip.L g l from sub_nonneg.mpr hq.le))
    linarith only [hd hz.ne',hc]
  obtain ⟨hl,hi⟩ := hi hn
  obtain ⟨hv,hw⟩ := hv hn ht
  unfold u at hu
  rw [PairStep.gain,hl,hv] at hu
  rw [← le_sub_iff_add_le',div_le_iff₀ (pow_pos (show 0<Strip.L g l from sub_pos.mpr hq) 2)]
  simp only [band_mass a.term.sel,probReal_univ,measureReal_empty,setIntegral_univ,
    setIntegral_empty] at hu hi hw
  rw [show cRank g l=Strip.L g l+2*q g-1 by rw [size_eq,one_price];ring]
  unfold pairValue
  linarith only [hu,hi,hw]

#print axioms patched_trial
end Colouring.Continuum.Residual.Arms.Swap.Lifting
