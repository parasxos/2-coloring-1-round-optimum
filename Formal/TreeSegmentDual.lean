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


open WeightedLayer (rise total)
variable {f:Rule} {r x y : I}

lemma baseline_eq (ha:Alternating f) :
    baseline f=q f*(1-q f)-WeightedLayer.total f := by
  have he : (∫ _ in Iio (lowerCut f),1-q f)=q f*(1-q f) := by
    rw [setIntegral_const,smul_eq_mul,massIio];rfl
  rw [←he,WeightedLayer.total,←integral_sub (integrable_const _) (WeightedLayer.rise_int ha).integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  unfold WeightedLayer.rise;ring

variable (d:Swap.Ready f r)
include d
lemma dual_missing (hy:HighAt (flipOuter f) y) :
    ∀ᵐ x:I,x<lowerCut (flipOuter f) →
      ((∫ z,D (flipOuter f) x z)-Hessian.outer (flipOuter f) x y)=
      baseline (flipOuter f)+plateauLength (flipOuter f)*WeightedLayer.rise (flipOuter f) x := by
  let g:=flipOuter f
  let M:=plateauRank g
  let t:=lowerCut g
  have hg:=flipOuter_meas d.fit.meas
  have ha:=flipOuter_alt d.fit.alt
  have hs:=d.fit.response.flip
  have hr:=ae_fwd (ae_after (reverse_outer.quasiMeasurePreserving.ae d.bitL))
  have he:=ae_fwd hy.right
  filter_upwards [hr,d.fit.short,volume.ae_ne (0:I)] with x hx hx' hn hu
  have hp:0<x:=lt_of_le_of_ne x.2.1 hn.symm
  have hv : upperTrace g x≤M:=hx' (hu.trans_le d.fit.right)
  let A:=Iio t
  let B:=Ioo t (upperTrace g x)
  let b:=A.indicator (fun z=>1-(upperTrace g z:ℝ))
  let v:=B.indicator (fun _=>plateauLength g)
  have hb:Integrable b volume:=(int_unit (ma ha) (a_box g)).indicator measurableSet_Iio
  have hw:Integrable v volume:=(integrable_const _).indicator measurableSet_Ioo
  have ib : (∫ z,b z)=baseline g:=integral_indicator measurableSet_Iio
  have iv : (∫ z,v z)=plateauLength g*WeightedLayer.rise g x:=by
    unfold v B
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
      massIoo (lowerCut_le_upperTrace g hp),mul_comm]
    rfl
  rw [miss_eq hg,←ib,←iv,←integral_add hb hw]
  apply integral_congr_ae
  filter_upwards [miss_point hy hg ha hs hp,he,hx,d.fit.band,volume.ae_ne t,
    volume.ae_ne (upperTrace g x)] with z hz ht hi hh hn₁ hn₂
  unfold b v
  rcases hn₁.lt_or_gt with h|h
  · rw [indicator_of_mem (show z∈A from h),indicator_of_notMem
      (show z∉B from fun h' => h.not_gt h'.1),add_zero]
    exact hz.2.2.1 h
  rw [indicator_of_notMem (show z∉A from h.not_gt),zero_add]
  rcases hn₂.lt_or_gt with h'|h'
  case inr =>
    rw [indicator_of_notMem (show z∉B from fun H=>h'.not_gt H.2)]
    exact hz.2.2.2 h'
  rw [indicator_of_mem (show z∈B from ⟨h,h'⟩)]
  have he:upperTrace g z=M:=hh ⟨h,h'.trans_le hv⟩
  change _ = 1-(M:ℝ)
  rw [←WeightedLayer.length,←integral_indicator_one measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ht,hi,volume.ae_ne M] with w hw hi hn
  rcases hn.lt_or_gt with hl|hl
  · have hb:g (z,w,y)=true:=hw.mpr (hl.trans_eq he.symm)
    rw [W_one hb,sub_self,mul_zero,indicator_of_notMem (show w∉Ioi M from hl.not_gt)]
  have hb:g (z,w,y)≠true:=mt hw.mp (he.trans_lt hl).not_gt
  have hc:g (x,z,w)=true:=(hi hl).mpr h'
  rw [W_one hc,W_zero hb,sub_zero,one_mul,indicator_of_mem (show w∈Ioi M from hl)]
  rfl

#print axioms dual_missing

end Colouring.Continuum.Residual.Arms.Lift
