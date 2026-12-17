module

public import StrictHingeArea

@[expose] public section


/-! W05. The exact Euler contribution retains the full unnormalized band mass. -/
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

open Mark
variable (d:Regime g h l)
include a b c d
theorem A_integral : (∫ v in J g l ×ˢ J g l,outX g h v)=Large.gap g*U g l := by
  rw [←U_area a b c d,area_indicator _ (measurableSet_le (inDeg_meas a.flat.meas) measurable_const),
    ←integral_const_mul]
  exact setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
    ((A_mass a b c d).mono fun _ hv h => hv h.1 h.2)

theorem B_mass : ∀ᵐ v:Pair,v.1∈Strip.band g → v.2∈Strip.band g →
    Mark.incoming g h l v=β g l := by
  filter_upwards [ae_before (B a b c d)] with v hv hx hy
  have he : (∫ x in J g l,Hessian.W h x v.1 v.2)=
      ∫ x in J g l,(leftSet g l).indicator (1:I→ℝ) x := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv] with x hh hx'
    by_cases hw:x∈leftSet g l
    · rw [indicator_of_mem hw,Pi.one_apply,Hessian.W_true ((hh hx' hx hy).mpr hw)]
    rw [indicator_of_notMem hw,Hessian.W_false (mt (hh hx' hx hy).mp hw)]
  change (∫ x in J g l,Hessian.W h x v.1 v.2)=_
  rw [he,integral_indicator_one (H_meas ..),measureReal_def,Measure.restrict_apply (H_meas ..),
    inter_eq_left.mpr (H_J ..)]
  exact H_mass (β_pos a c).le (β_cap _ _)

lemma first_integral : (∫ v in J g l ×ˢ J g l,firstTerm g h l v) =
    (q g-l)*(Large.gap g*U g l) := by
  rw [←A_integral a b c d,←integral_const_mul]
  refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  filter_upwards [interior a b c,A_mass a b c d,hinge_in a b c d] with v hv hw hh hx
  unfold firstTerm
  rcases hh hx.1 hx.2 with ⟨hl,_⟩|⟨_,hl⟩
  · have he : Mark.incoming g h l v=0 := by linarith only [hv hx.1 hx.2,hl]
    rw [he,sub_zero]
  rw [hw hx.1 hx.2,incomingTrace,indicator_of_notMem (show v∉{v|inDeg g v≤l} from hl),
    mul_zero,mul_zero,mul_zero]

lemma second_integral : (∫ v in J g l ×ˢ Strip.band g,secondTerm g h l v)=0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  filter_upwards [ae_after (B a b c d),ae_before (A_zero_of a b c d.phase.toBorder)]
    with v hv hw hx
  unfold secondTerm
  by_cases hh:v.1∈leftSet g l
  · have he : Mark.incoming g h l v=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hw] with z hz h'
      exact Hessian.W_false (hz h' hh hx.2)
    simp [he]
  have he : outX g h v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv] with z hz h'
    exact Hessian.W_false (mt (hz hx.1 hx.2 h').mp hh)
  simp [he]

lemma third_integral : (∫ v in Strip.band g ×ˢ Strip.band g,thirdTerm g h l v) =
    Large.gap g^2*(2*(q g-l)*β g l) := by
  have hs := cube_zero_of a b c d.phase.toBorder
  have he : (∫ v in Strip.band g ×ˢ Strip.band g,thirdTerm g h l v) =
      (∫ _ in Strip.band g ×ˢ Strip.band g,2*(q g-l)*β g l) := by
    refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    filter_upwards [ae_before hs,ae_after hs,B_mass a b c d] with v hv hw hh hx
    have hi : inX g h v=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hv] with z hz h'
      exact Hessian.W_false (hz h' hx.1 hx.2)
    have ho : outX g h v=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hw] with z hz h'
      exact Hessian.W_false (hz hx.1 hx.2 h')
    rw [thirdTerm,hi,ho,hh hx.1 hx.2]
    ring
  rw [he,setIntegral_const,smul_eq_mul,Tree.vprod,band_mass a.term.sel,Large.gap,sq]

theorem interface : Mark.interface g h l = Large.gap g*(height g l+Large.gap g)*
    (U g l+2*Large.gap g*β g l) := by
  rw [Mark.interface,first_integral a b c d,second_integral a b c d,third_integral a b c d,
    Mark.height_gap]
  ring

#print axioms interface


end Colouring.Continuum.Residual.Arms
