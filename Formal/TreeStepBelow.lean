module

public import TreeStepRows

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}


namespace Pins
variable (d:Pins f r)
include d
theorem rise_eq {a:I} (ha:a≤endT f) :
    (∫ y in Ioo a (lowerCut f),WeightedLayer.rise f y)=WeightedLayer.total f := by
  rw [WeightedLayer.total,←integral_indicator measurableSet_Ioo,←integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [d.flat,volume.ae_ne a] with z hz hn
  rcases lt_or_gt_of_ne hn with h|h
  · rw [indicator_of_notMem (show z∉Ioo a (lowerCut f) from fun he=>h.not_ge he.1.le),
      indicator_of_mem (show z∈Iio (lowerCut f) from ((h.trans_le ha).trans d.order)),
      WeightedLayer.rise,(hz (h.trans_le ha)).1,q,sub_self]
  simp [indicator,h]

theorem tail_eq :
    (∫ y in Ioo (endT f) (lowerCut f),1-(upperTrace f y:ℝ))=
      (q f-t f)*(1-q f)-WeightedLayer.total f := by
  rw [←d.rise_eq le_rfl]
  have hc : (q f-t f)*(1-q f)=(∫ _ in Ioo (endT f) (lowerCut f),1-q f) := by
    rw [setIntegral_const,smul_eq_mul,massIoo d.order.le];rfl
  rw [hc,←integral_sub (integrable_const _) (WeightedLayer.rise_int d.state.alt).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun _=>by unfold WeightedLayer.rise;ring)

def payment (f:Rule) (r y:I) := (1-t f)*(1-(r:ℝ)-tailWidth f y)
omit d in
lemma payment_bd (ha:Alternating f) (r:I) : Bounded (payment f r) :=
  (Bounded.const _).mul ((Bounded.const _).sub ((Bounded.const _).sub
    (Bounded.unit (upperTrace_mono ha).measurable.subtype_val fun y=>(upperTrace f y).2)))

theorem payment_int :
    (∫ y in Ioo r (lowerCut f),payment f r y)=
      (1-t f)*((q f-r)^2+WeightedLayer.total f) := by
  rw [←d.rise_eq d.state.right.le]
  have hc : (q f-r)^2=(∫ _ in Ioo r (lowerCut f),q f-r) := by
    rw [setIntegral_const,smul_eq_mul,massIoo d.state.left.le,sq];rfl
  rw [hc,←integral_add (integrable_const _) (WeightedLayer.rise_int d.state.alt).integrableOn,
    ←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _=>by unfold payment tailWidth WeightedLayer.rise;ring)

theorem low_difference :
    ∀ᵐ p:Pair,window f (Ioi r) (1-(r:ℝ)) p - window f (Ioi (endT f)) (1-(r:ℝ)) p =
      line (Ioo r (lowerCut f)) (Ioo r (endT f)) (payment f r) p.swap +
      tile (Ioo r (endT f)) (Ioi (lowerCut f)) ((1-(r:ℝ))^2) p +
      wedge (Ioo (endT f) (lowerCut f)) (upperTrace f) ((t f-r)*(1-(r:ℝ))) p := by
  have hr:r<endT f:=d.state.right
  have ho:endT f<lowerCut f:=d.order
  filter_upwards [d.below,d.above,d.silent,measurePreserving_fst.quasiMeasurePreserving.ae
    (volume.ae_ne (endT f)),measurePreserving_snd.quasiMeasurePreserving.ae
    ((volume.ae_ne (endT f)).and (volume.ae_ne (lowerCut f)))] with p hl hh hs ht ⟨hu,hq⟩
  have hw (hy:p.2<endT f) (hx:endT f<p.1):¬upperTrace f p.1<p.2 :=
    fun h=>((hy.trans ho).not_ge ((lowerCut_le_upperTrace f (d.state.pos.trans (hr.trans hx))).trans h.le))
  rcases lt_or_gt_of_ne ht with hx|hx
  · have hx':=hx.not_gt
    by_cases h:r<p.1
    · by_cases h':r<p.2
      · rcases lt_or_gt_of_ne hq with v|v
        · simp [window,line,tile,wedge,shape,indicator,h,h',hx,hx',v,v.not_gt,
            (hl hx h').1 v,payment]
        simp [window,line,tile,wedge,shape,indicator,h,h',hx,hx',v,v.not_gt,(hl hx h').2 v]
      have hq':=not_lt.mpr ((le_of_not_gt h').trans d.state.left.le)
      simp [window,line,tile,wedge,shape,indicator,h',hx',hq']
    simp [window,line,tile,wedge,shape,indicator,h,hx']
  rcases lt_or_gt_of_ne hu with hy|hy
  · have he:=hs hx hy
    simp [window,line,tile,wedge,shape,indicator,hx.not_gt,hy.not_gt,hw hy hx,he]
  simpa [window,line,tile,indicator,hx.not_gt,hx,hy,hr.trans hx,hr.trans hy] using hh hx hy

end Pins
#print axioms Pins.low_difference

end Colouring.Continuum.Residual.Arms.Step

