module

public import StrictWeightedSplit

@[expose] public section


/-! R13. The gain for the trial at a new rank, with the full band bonus. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
namespace Swap
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d:Regime g h l)


include a c

theorem bonus_guest : bonus g l (guest g l)=Large.gap g*cRank g l*β g l := by
  simp only [bonus,guest,integral_zero,zero_add,mul_zero,add_zero]
  rw [bandBit,integral_indicator_one (H_meas ..),measureReal_def,
    Measure.restrict_apply (H_meas ..),inter_eq_left.mpr (H_J ..)]
  exact congrArg (_*·) (H_mass (β_pos a c).le (β_cap _ _))

lemma full_side :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (outDeg g v≤l → missingOut g h l v=Strip.L g l) ∧
      (inDeg g v≤l → missingIn g h l v=Strip.L g l) := by
  filter_upwards [ae_before c.blocks.residual,ae_after c.blocks.residual] with v hv hw hx hy
  constructor
  · intro hn
    have he : missingOut g h l v=∫ _ in J g l,(1:ℝ) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hw] with z hz h'
      rw [Hessian.W_false (show h (v.1,v.2,z)≠true from fun h =>
        cut_high a.flat.alt hn h'.2 ((hz hx.2 hy.2 h'.2).symm.trans h)),sub_zero]
    rw [he,setIntegral_const,smul_eq_mul,mul_one]
    exact massIoo (child_gap a c.blocks).1.le
  intro hn
  have he : missingIn g h l v=∫ _ in J g l,(1:ℝ) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv] with z hz h'
    rw [Hessian.W_false (show h (z,v.1,v.2)≠true from fun h =>
      cut_high (flipOuter_alt a.flat.alt) (x:=v.2) (y:=v.1) hn h'.2
        ((hz h'.2 hx.2 hy.2).symm.trans h)),sub_zero]
  rw [he,setIntegral_const,smul_eq_mul,mul_one]
  exact massIoo (child_gap a c.blocks).1.le

omit a c in
private lemma hinge {S:Set Pair} (v:Pair) (r:ℝ) (hr:v∈S → r=Strip.L g l) :
    (1-S.indicator (1:Pair→ℝ) v)*(price g-r)=price g-r+cRank g l*S.indicator (1:Pair→ℝ) v := by
  by_cases hv:v∈S
  · rw [indicator_of_mem hv,Pi.one_apply,hr hv,height_id]
    unfold price cRank
    ring
  rw [indicator_of_notMem hv]
  ring

include b d
theorem payoff_guest :
    payoff g h l (guest g l) = 2*price g*(Strip.L g l)^2 -
      2*(∫v in J g l ×ˢ J g l ×ˢ J g l,1-bits h v) + cRank g l*(U g l+V g l) := by
  let L := missingOut g h l
  let R := missingIn g h l
  let S := J g l ×ˢ J g l
  have hs : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hL : Bounded L := miss_after_bd c.blocks.meas g l
  have hR : Bounded R := miss_prior_bd c.blocks.meas g l
  have hT := outgoing_bd a.flat.meas l
  have hP := incoming_bd a.flat.meas l
  have h₁ := (Bounded.const (2*price g)).sub hL
  have h₂ := h₁.sub hR
  have h₃ := (hP.add hT).int.const_mul (cRank g l)
  have he : payoff g h l (guest g l) = ∫ v in S,
      2*price g-L v-R v+cRank g l*(incomingTrace g l v+outgoingTrace g l v) := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [full_side a c] with v hv h'
    simp only [guest,zero_mul,add_zero,incomingTrace,outgoingTrace]
    rw [hinge v _ (hv h'.1 h'.2).1,hinge v _ (hv h'.1 h'.2).2]
    unfold L R
    ring
  have h₄ : (∫ v in S, L v) = rawMass g h l :=
    (triple_last (paid_bd c.blocks.meas) measurableSet_Ioo).symm
  have h₅ : (∫ v in S,R v)=rawMass g h l := in_out_split c.blocks.meas _
  have h₆ : (∫ v in S,incomingTrace g l v)=U g l :=
    (area_indicator _ (measurableSet_le (inDeg_meas a.flat.meas) measurable_const)).symm.trans
      (U_area a b c d)
  have h₇ : (∫ v in S,outgoingTrace g l v)=V g l :=
    (area_indicator _ (measurableSet_le (outDeg_meas a.flat.meas) measurable_const)).symm.trans
      (V_area a b c d)
  erw [he,integral_add h₂.int.integrableOn h₃.integrableOn,
    integral_sub h₁.int.integrableOn hR.int.integrableOn,
    integral_sub (integrable_const _) hL.int.integrableOn,integral_const_mul (cRank g l),
    integral_add hP.int.integrableOn hT.int.integrableOn,h₄,h₅,h₆,h₇,
    setIntegral_const,smul_eq_mul,Tree.vprod,massIoo (child_gap a c.blocks).1.le]
  unfold rawMass Strip.L q
  ring

#print axioms bonus_guest
#print axioms payoff_guest
end Swap
end Colouring.Continuum.Residual.Arms
