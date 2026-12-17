module

public import StrictAnchorOrder

@[expose] public section


/-! W00. Integrate excess only over the interval between the two low cutoffs. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def FlatJoint (g:Rule) (l:I) :=
  ∀ᵐ x:I,x∈cradle g l → leftCost g l x=0 ∧ rightCost g l x=0

lemma low_total {A B:Set I} {F:I→ℝ} {M:ℝ}
    (ha:MeasurableSet A) (hb:MeasurableSet B) (hs:A⊆B)
    (hi:Integrable F volume) (he:∀ᵐ z,z∈A→F z=0) (hm:∀ᵐ z,z∈B→F z≤M) :
    (∫ z in B,F z)≤(volume.real B-volume.real A)*M := by
  have hh : (∫ z in A,F z)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' ha];exact he
  have hw : (∫ z in B\A,F z) ≤ (∫ _ in B\A,M) :=
    setIntegral_mono_on_ae hi.integrableOn (integrable_const _) (hb.diff ha)
      (hm.mono fun _ hz h=>hz h.1)
  rwa [setIntegral_sdiff ha hi.integrableOn hs,hh,sub_zero,setIntegral_const,smul_eq_mul,
    measureReal_sdiff hs ha] at hw

include a b c
theorem mixed_outcome {Q T F x₀:ℝ} (hd:JointCap f g l Q T F x₀)
    (hp:0≤pen f g l x₀) (hb:MixedBound g l Q T (pen f g l x₀)) :
    FlatJoint g l := by
  obtain ⟨_,_,_,hk,hl,hr⟩ := midpoint_bounds a b c
  obtain ⟨hX,hY,hx,hy,hC⟩ := hd
  exact mixed_zero a b c (div_pos (upos a.term.sel) (by norm_num : (0:ℝ)<16))
    hk hl hr hX hY hx hy hp (Swap.bounds a b c).joint.le hC hb

theorem left_sliver (hd:FlatJoint g l) (ht:β g l≤α g l) :
    A₀ g l=0 ∧ B₀ g l≤(α g l-β g l)*(K₀ g l-height g l/2) := by
  have hs : leftSet g l⊆rightSet g l := H_sub ht
  have he := low_total (show MeasurableSet (leftSet g l) from H_meas ..)
    (H_meas ..) hs (right_bd a.flat.meas _).int
    (hd.mono fun _ hz h => (hz ⟨hs h,h⟩).2) (arm_gaps a b c).1
  rw [H_mass (α_pos c).le (α_cap ..),H_mass (β_pos a c).le (β_cap ..)] at he
  refine ⟨?_,he⟩
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
  exact hd.mono fun _ hz h => (hz ⟨hs h,h⟩).1

theorem right_sliver (hd:FlatJoint g l) (ht:α g l≤β g l) :
    B₀ g l=0 ∧ A₀ g l≤(β g l-α g l)*(K₀ g l-height g l) := by
  have hs : rightSet g l⊆leftSet g l := H_sub ht
  have he := low_total (show MeasurableSet (rightSet g l) from H_meas ..)
    (H_meas ..) hs (left_bd a.flat.meas _).int
    (hd.mono fun _ hz h => (hz ⟨h,hs h⟩).1) (arm_gaps a b c).2
  rw [H_mass (α_pos c).le (α_cap ..),H_mass (β_pos a c).le (β_cap ..)] at he
  refine ⟨?_,he⟩
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
  exact hd.mono fun _ hz h => (hz ⟨h,hs h⟩).2

#print axioms mixed_outcome
#print axioms left_sliver
#print axioms right_sliver


end Colouring.Continuum.Residual.Arms
