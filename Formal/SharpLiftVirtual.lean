module

public import SharpLiftMixed

@[expose] public section


/-! W12. Arbitrary precision top placements from existing ranks.
All exceptional sets are measured in the original product law. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip
open Hessian (N D W W_false W_true)
open WeightedLayer (selected Pinned pairValue HighTest)
open Collapse (Bounded)
variable {f:Rule} {r x y : I} (d:State f r)
include d

variable (ho:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    (ho':∀ᵐ x:I,lowerCut (flipOuter f)<x → upperTrace (flipOuter f) x=1)
    (hn:∀ᵐ p:Pair,threshold f p≠1)
    (_hh:HighTest f r) (hh':HighTest (flipOuter f) r)
    (HC:∀ᵐ x:I,x<lowerCut f → WeightedLayer.rise f x ≤ 1+(r:ℝ)-q f-t f)
    (HC':∀ᵐ x:I,x<lowerCut (flipOuter f) → WeightedLayer.rise (flipOuter f) x ≤ 1+(r:ℝ)-t f-q f)
    {ε:ℝ}

include ho ho' hn
lemma State.top_value (he:0<ε) :
    ∃ w:I,w<1 ∧ ∀ x:I,x∈Ioo w 1 →
      tolerance f x < ε ∧ tolerance (flipOuter f) x < ε ∧ middle f x < ε ∧
      1+(r:ℝ)-t f<(x:ℝ) ∧ 1+(r:ℝ)-q f<(x:ℝ) := by
  by_contra! h
  obtain ⟨v,_,hv,hv'⟩:=exists_seq_strictMono_tendsto' (show (0:I)<1 by exact zero_lt_one)
  choose x hm hh using fun n=>h (v n) (hv n).2
  have hx:∀ n,x n<1:=fun n=>(hm n).2
  have ht:Tendsto x atTop (𝓝 1):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    hv' tendsto_const_nhds (fun n=>(hm n).1.le) (fun n=>(hm n).2.le)
  have hc:Tendsto (fun n=>(x n:ℝ)) atTop (𝓝 1):=(continuous_subtype_val.tendsto (1:I)).comp ht
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩:=(((face_limit d ho hx ht).eventually
    (Ioi_mem_nhds (show 1-full f-ε<1-full f by linarith only [he]))).and
    (((face_limit d.flip ho' hx ht).eventually
    (Ioi_mem_nhds (show 1-full (flipOuter f)-ε<1-full (flipOuter f) by linarith only [he]))).and
    (((middle_limit d hn hx ht).eventually (Iio_mem_nhds he)).and
    ((hc.eventually (Ioi_mem_nhds (show 1+(r:ℝ)-t f<1 by linarith only [show (r:ℝ)<t f from d.right]))).and
    (hc.eventually (Ioi_mem_nhds (show 1+(r:ℝ)-q f<1 by linarith only [show (r:ℝ)<q f from d.left]))))))).exists
  exact (hh n (sub_lt_comm.mp h₁) (sub_lt_comm.mp h₂) h₃ h₄).not_gt h₅

include _hh hh' HC HC'
lemma virtual (he:0<ε) :
    ∃ w:I,w<1 ∧ ∀ᵐ p:Pair,p.2∈Ioo w 1 →
      (p.1∈Ioo w 1 → HH f r 0-ε≤ self f r p) ∧
      (p.1<lowerCut f → p.1<lowerCut (flipOuter f) →
        |bridge f r p-(mix f r-(r:ℝ)*WeightedLayer.rise (flipOuter f) p.1-
          (r:ℝ)*WeightedLayer.rise f p.1)|≤ε) := by
  obtain ⟨w,hw,hu⟩:=d.top_value ho ho' hn (show 0<ε/8 by linarith)
  obtain ⟨x,hx,h₁⟩:=low_hit (d.pos.trans d.left) HC
  obtain ⟨y,hy,h₂⟩:=low_hit (d.pos.trans d.right) HC'
  have hq : q f≤1+(r:ℝ)-t f := by
    have hz:=h₁ hx.2
    unfold WeightedLayer.rise at hz
    linarith only [hz,show q f≤(upperTrace f x:ℝ) from lowerCut_le_upperTrace f hx.1]
  have ht : t f≤1+(r:ℝ)-q f := by linarith only [hq]
  refine ⟨w,hw,?_⟩
  filter_upwards [d.high_self ho hh',d.high_mix,measurePreserving_fst.quasiMeasurePreserving.ae HC,
    measurePreserving_fst.quasiMeasurePreserving.ae HC'] with p hv hm hl hr hy
  obtain ⟨a,b,c,h₃,h₄⟩:=hu p.2 hy
  constructor
  · intro hx
    obtain ⟨e,g,_,h₅,h₆⟩:=hu p.1 hx
    linarith only [hv hx.2 hy.2 (hq.trans_lt h₅) (ht.trans_lt h₆)
      (hq.trans_lt h₃) (ht.trans_lt h₄),he,e,g,c]
  intro hx hz
  have hl' : (upperTrace f p.1:ℝ)<p.2 := by
    have hw:=hl hx
    unfold WeightedLayer.rise at hw
    linarith only [hw,h₃]
  have hr' : (upperTrace (flipOuter f) p.1:ℝ)<p.2 := by
    have hw:=hr hz
    rw [WeightedLayer.rise,show q (flipOuter f)=t f from rfl] at hw
    linarith only [hw,h₄]
  obtain ⟨hu,hv⟩:=hm hy.2 hx hz hl' hr'
  exact abs_le.mpr ⟨le_trans (by linarith only [he,c]) hu,le_trans hv (by linarith only [he,a,b])⟩

#print axioms virtual
end Colouring.Continuum.Residual.Arms.Lift
