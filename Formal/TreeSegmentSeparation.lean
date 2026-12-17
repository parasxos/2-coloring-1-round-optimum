module

public import TreeSegmentMissing

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)

open Collapse
open WeightedLayer (rise total)
variable {f:Rule} {r x y : I}

lemma outer_degree (hy:HighAt f y) (hf:Measurable f) {L M:I}
    (ht:∀ᵐ p:I×I,threshold f p=1 ↔ L<p.1 ∧ M<p.2) :
    ∀ᵐ x:I,L<x → D f x y = 1-(M:ℝ) := by
  filter_upwards [ae_fwd ht,ae_fwd hy.center] with x hx hw hl
  exact degree_tail hf ((hw.and hx).mono fun _ hz=>hz.1.trans
    (hz.2.trans (and_iff_right hl)))

lemma mixed_Z (hy:HighAt f y)
    (hf:Measurable f) (ha:Alternating f) (h:OneAtTies (1-(r:ℝ)) f)
    {L M:I} (hl:lowerCut f≤L) (he:upperCut f=(L:ℝ))
    (ht:∀ᵐ p:I×I,threshold f p=1 ↔ L<p.1 ∧ M<p.2) :
    ∀ᵐ x:I,x<lowerCut f → Z f x y=1-(∫ z,D f z x)-
    (1-(M:ℝ))*max ((upperTrace f x:ℝ)-L) 0 := by
  filter_upwards [hy.sections,full_late ha h] with x hx hn hq
  have hu : (∫ z, (1:ℝ)-N f x z) = 1-∫ z, D f z x := by
    have hi := ((N_bd hf).comp (show Measurable (fun z : I => (x,z)) by fun_prop)).int
    rw [integral_sub (integrable_const _) hi,N_D hf]
    simp
  let S:= Ioo L (upperTrace f x)
  let G:= S.indicator (fun _=>1-(M:ℝ))
  have hg: Integrable G volume := (integrable_const _).indicator measurableSet_Ioo
  have hh:(∫ z,G z)=(1-(M:ℝ))*max ((upperTrace f x:ℝ)-L) 0:=by
    unfold G S
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,measureReal_def,
      unitInterval.volume_Ioo,ENNReal.toReal_ofReal',mul_comm]
  have hi := ((N_bd hf).comp (show Measurable (fun z : I => (x,z)) by fun_prop)).int
  rw [← hu,← hh]
  erw [←integral_sub ((integrable_const _).sub hi) hg]
  apply integral_congr_ae
  filter_upwards [hx.1,hy.zero hf ha,hn hq,outer_degree hy hf ht,
    volume.ae_ne (upperTrace f x),volume.ae_ne L] with z hz hh hp hp' hn' hn
  unfold G S
  simp only [Pi.sub_apply]
  rcases hn'.lt_or_gt with h'|h'
  case inr =>
    rw [W_zero (mt hz.mp h'.not_gt),hp h',sub_self,zero_mul,indicator_of_notMem
      (show z∉Ioo L (upperTrace f x) from fun he=>h'.not_gt he.2),sub_zero]
  rw [W_one (hz.mpr h'),one_mul]
  rcases hn.lt_or_gt with hh'|hh'
  · rw [hh (lt_of_lt_of_eq (show (z:ℝ)<L from hh') he.symm),indicator_of_notMem
      (show z∉Ioo L (upperTrace f x) from fun he=>hh'.not_gt he.1)]
  rw [hp' hh',indicator_of_mem (show z∈Ioo L (upperTrace f x) from ⟨hh',h'⟩)]

#print axioms mixed_Z

end Colouring.Continuum.Residual.Arms.Lift
