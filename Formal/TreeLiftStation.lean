module

public import TreeLiftSlots
public import TreeLiftDerivative
public import TreeLiftStrict

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

lemma action_score (hk:Measurable k) {S:Set I} (hs:MeasurableSet S) (τ:ℝ) :
    HasDerivAt (fun x=> score k τ (weight (S.indicator (1:I→ℝ)) x))
      (∫ y in S,Tree.clone τ (event k) y) 0 := by
  simp_rw [as_slots hk (Split.bweight (Bounded.one.indicator hs) _)]
  exact WeightedLayer.all_deriv hk hs τ

variable (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k)
    (hg:Guard (residual g l) k) (he:WeightedLayer.value k r=WeightedLayer.value (residual g l) r)
include a b c hr hk hg he

lemma station_ae : ∀ᵐ y:I,Tree.clone (1-(r:ℝ)) (event k) y =
    Tree.clone (1-(r:ℝ)) (event (residual g l)) y := by
  let F:=residual g l
  let τ:=1-(r:ℝ)
  have hf:Measurable F:=residual_meas (child_gap a c.blocks).1 a.flat.meas
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  have hq:=tpos a.term.sel
  have hh:=WeightedLayer.clone_int hk τ
  have hj:=WeightedLayer.clone_int hf τ
  have ho : (Tree.clone τ (event k)-Tree.clone τ (event F))=ᵐ[volume] 0 := by
    apply (hh.sub hj).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hs _
    let v:=S.indicator (1:I→ℝ)
    let δ:=(∫ z,v z)*Strip.L g l/t g
    have hu : (∫ z,v z)-δ*t g/Strip.L g l=0 := by
      unfold δ;rw [div_mul_cancel₀ _ hq.ne',mul_div_cancel_right₀ _ hp.ne',sub_self]
    have hv:Bounded v:=Bounded.one.indicator hs
    have hz:=null_deriv a b c hr hk hg he hv δ
    simp only [hu,mul_zero,add_zero] at hz
    simp only [Pi.sub_apply]
    rw [integral_sub hh.integrableOn hj.integrableOn]
    exact ((action_score hk hs τ).sub (action_score hf hs τ)).unique hz
  exact ho.mono fun _ h=>sub_eq_zero.mp h

lemma station_top (ha:Alternating k) :
    Tree.actionScore (1-(r:ℝ)) k (Tree.top k)=Tree.actionScore (1-(r:ℝ)) (residual g l)
      (Tree.top (residual g l)) := by
  have hq:=(child_gap a c.blocks).1
  have hf:=residual_meas hq a.flat.meas
  obtain ⟨z,hz,ht,h₀⟩:=Action.sample_high (station_ae a b c hr hk hg he)
  have hu : Tendsto z atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩
  apply tendsto_nhds_unique_of_eventuallyEq ((Tree.top_lim _ hk ha).comp hu)
    ((Tree.top_lim _ hf (residual_alt hq a.flat.alt)).comp hu)
  exact Eventually.of_forall fun n=>by simp only [Function.comp_apply,Tree.score_eq,h₀ n]

omit hk hg he in
theorem stable : Stable (residual g l) r :=
  ⟨fun _ hk hg=>maximal a b c hr hk hg,
   fun _ hk hg he=>same_mean a b c hr hk hg he,
   fun _ hk ha hg he=>station_top a b c hr hk hg he ha,
   fun _ hk hg he=>strict a b c hr hk hg he⟩

#print axioms stable

end Colouring.Continuum.Residual.Arms.Swap.Lifting
