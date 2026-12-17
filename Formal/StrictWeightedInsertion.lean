module

public import StrictWeightedAverage
public import TreeTransportFields

@[expose] public section


/-! W07. All four incoming and outgoing charges keep the same scale under transport. -/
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

open Hessian (W N_bd D_bd)
lemma act_bd (g:Rule) (hh:Measurable h) (l x:I) :
    Bounded (fun v:Pair =>
      (1-W h x v.1 v.2)*(price g-missingOut g h l v) +
      (1-W h v.1 x v.2)*(price g-missingIn g h l (v.1,x)-missingOut g h l (x,v.2)) +
      (1-W h v.1 v.2 x)*(price g-missingIn g h l v)) := by
  let k := Bounded.const (X:=Pair) (price g)
  have hl : Bounded (fun v:Pair => 1-W h x v.1 v.2) :=
    (paid_bd hh).comp (measurable_const.prodMk measurable_id)
  have hc : Bounded (fun v:Pair => 1-W h v.1 x v.2) := (paid_bd hh).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hr : Bounded (fun v:Pair => 1-W h v.1 v.2 x) := (paid_bd hh).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hn := miss_prior_bd hh g l
  have hd := miss_after_bd hh g l
  exact ((hl.mul (k.sub hd)).add (hc.mul ((k.sub
    (hn.comp (measurable_fst.prodMk measurable_const))).sub
      (hd.comp (measurable_const.prodMk measurable_snd))))).add (hr.mul (k.sub hn))

lemma three_ways {P:T→Prop} (h:∀ᵐ v:T,P v) : ∀ᵐ x:I,∀ᵐ v:Pair,
    P (x,v.1,v.2) ∧ P (v.1,x,v.2) ∧ P (v.1,v.2,x) := by
  have mp : MeasurePreserving (fun v:T => (v.2.1,v.2.2,v.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have pm : MeasurePreserving (fun v:T => (v.2.1,v.1,v.2.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp mp
  have he := h.and ((pm.quasiMeasurePreserving.ae h).and (mp.quasiMeasurePreserving.ae h))
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

variable (d:Regime g h l)
include a b c d
set_option maxHeartbeats 600000 in
theorem scaled_action {τ:ℝ} (ht:Strip.L g l*τ=price g) :
    ∀ᵐ x:I,Strip.L g l^3*Tree.actionScore τ (residual g l) (Tree.actions (residual g l) x) =
      action g h l (ι g l x) := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [three_ways (Swap.bits_map a c),ae_rev (scaled_in a b c d),
    ae_fwd (scaled_out a b c d)] with x hw hn hd
  rw [action,ι_integral₂ hq (act_bd g c.blocks.meas l (ι g l x)),action_formula (residual_meas hq a.flat.meas),
    pow_succ,mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw,scaled_in a b c d,scaled_out a b c d,
    measurePreserving_fst.quasiMeasurePreserving.ae hn,
    measurePreserving_snd.quasiMeasurePreserving.ae hd] with v hv hi ho hm hj
  change _ = (1-bits h (ι₃ g l (x,v.1,v.2)))*(price g-missingOut g h l (ι₂ g l v))+
      (1-bits h (ι₃ g l (v.1,x,v.2)))*(price g-missingIn g h l (ι₂ g l (v.1,x))-
        missingOut g h l (ι₂ g l (x,v.2)))+
      (1-bits h (ι₃ g l (v.1,v.2,x)))*(price g-missingIn g h l (ι₂ g l v))
  rw [hv.1,hv.2.1,hv.2.2,←hi.1,←ho.1,←hm.1,←hj.1,←ht]
  unfold W N Hessian.D
  ring

#print axioms scaled_action


end Colouring.Continuum.Residual.Arms
