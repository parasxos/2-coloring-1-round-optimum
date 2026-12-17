module

public import StrictWeightedScore

@[expose] public section


/-! W07. On any removed exterior section, the adjacent product vanishes. -/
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

open Hessian (W W_false W_true)
variable (d:Regime g h l)
abbrev cutIn (g h:Rule) (l:I) := paidPrior h (initial g l)
abbrev cutOut (g h:Rule) (l:I) := paidAfter h (initial g l)
def smaller (g:Rule) (l:I) := J g l \ initial g l
lemma smaller_meas (g:Rule) (l:I) : MeasurableSet (smaller g l) :=
  measurableSet_Ioo.diff (H_meas ..)
lemma smaller_in (g:Rule) (l:I) : smaller g l⊆J g l := sdiff_subset

include a b c d
theorem cut_in : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (cutIn g h l v=cRank g l*incomingTrace g l v) ∧
    (incomingTrace g l v=0 ∨ missingOut g h l v=0) := by
  filter_upwards [ae_before (incoming_action a b c d),ae_before d.phase.forward] with v hv hw hx hy
  constructor
  · have hm : volume.real (initial g l)=cRank g l := H_mass d.phase.pos.le d.phase.size
    rw [←hm,←smul_eq_mul,←setIntegral_const]
    refine setIntegral_congr_ae (H_meas ..) ?_
    filter_upwards [hv] with z hz h'
    change 1-W h z v.1 v.2=_
    by_cases h₁:inDeg g v≤l
    · rw [W_false ((hz h' hx hy).mpr h₁),sub_zero,incomingTrace,indicator_of_mem
        (show v∈{v|inDeg g v≤l} from h₁),Pi.one_apply]
    have he : h (z,v)=true := by_contra fun e => h₁ ((hz h' hx hy).mp e)
    rw [W_true he,sub_self,incomingTrace,indicator_of_notMem
      (show v∉{v|inDeg g v≤l} from h₁)]
  by_cases h₁:inDeg g v≤l
  · right
    obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hv.and hw)
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ht hi hx hy ((he hi hx hy).mpr h₁)] with z hz h'
    exact sub_eq_zero.mpr (W_true (hz (.inl h'))).symm
  exact .inl (indicator_of_notMem (show v∉{v|inDeg g v≤l} from h₁) _)

theorem cut_out : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (cutOut g h l v=cRank g l*outgoingTrace g l v) ∧
    (outgoingTrace g l v=0 ∨ missingIn g h l v=0) := by
  filter_upwards [ae_after (outgoing_action a b c d),ae_after d.phase.backward] with v hv hw hx hy
  constructor
  · have hm : volume.real (initial g l)=cRank g l := H_mass d.phase.pos.le d.phase.size
    rw [←hm,←smul_eq_mul,←setIntegral_const]
    refine setIntegral_congr_ae (H_meas ..) ?_
    filter_upwards [hv] with z hz h'
    change 1-W h v.1 v.2 z=_
    by_cases h₁:outDeg g v≤l
    · rw [W_false ((hz hx hy h').mpr h₁),sub_zero,outgoingTrace,indicator_of_mem
        (show v∈{v|outDeg g v≤l} from h₁),Pi.one_apply]
    have he : h (v.1,v.2,z)=true := by_contra fun e => h₁ ((hz hx hy h').mp e)
    rw [W_true he,sub_self,outgoingTrace,indicator_of_notMem
      (show v∉{v|outDeg g v≤l} from h₁)]
  by_cases h₁:outDeg g v≤l
  · right
    obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hv.and hw)
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ht hx hy hi ((he hx hy hi).mpr h₁)] with z hz h'
    exact sub_eq_zero.mpr (W_true (hz h')).symm
  exact .inl (indicator_of_notMem (show v∉{v|outDeg g v≤l} from h₁) _)

#print axioms cut_in
#print axioms cut_out


end Colouring.Continuum.Residual.Arms
