module

public import TreeLiftMark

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

open WeightedLayer (ProductLaw)

lemma parent_deriv (hh:Measurable h) (ho:Optimal 0 h) (hw:Bounded w) :
    HasDerivAt (fun x=>Split.value h (weight w x)) ((∫ p,Collapse.linear₄ w p)*Split.value h 1) 0 := by
  have he:ProductLaw (fun x=>Tree.power₄ (weight w x)) (Collapse.linear₄ w) := by
    have hu:Collapse.linear₄ w=fun p:Tree.Quad=>w p.1+(w p.2.1+(w p.2.2.1+w p.2.2.2)) := by
      funext p;unfold Collapse.linear₄ Collapse.linear₃;ring
    rw [hu]
    exact ProductLaw.prepend (hw.comp measurable_fst) (ProductLaw.prepend (hw.comp measurable_snd.fst)
      (ProductLaw.prepend (hw.comp measurable_snd.snd.fst) (ProductLaw.one (hw.comp measurable_snd.snd.snd))))
  have hb:=((bbits hh).comp (measurable_snd (α:=I))).sub (Collapse.bcoll hh)
  have ht:=Collapse.first_order hh (Split.best hh ho) hw
  have hx:(∫ p, Collapse.linear₄ w p*(bits h p.2-Collapse.coll h p))=
      (∫ p,Collapse.linear₄ w p)*Split.value h 1 := by
    rw [←sub_eq_zero,←integral_mul_const,←integral_sub (he.rate.mul hb).int
      (he.rate.int.mul_const _),←ht]
    apply integral_congr_ae
    filter_upwards with p
    rw [Collapse.centered hh,Split.plain hh];ring
  rw [←hx]
  exact he.diff hb

variable (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k)
    (hg:Guard (residual g l) k) (he:WeightedLayer.value k r=WeightedLayer.value (residual g l) r)
include a b c hr hk hg he

lemma null_deriv (hv:Bounded v) (δ:ℝ) :
    HasDerivAt (fun x=>
      let τ:=1-(r:ℝ)+x*((∫ z,v z)-δ*t g/Strip.L g l)
      score k τ (weight v x)-score (residual g l) τ (weight v x)) 0 0 := by
  have hw:=bounded_mark hv δ g l
  have hi:=parent_deriv (measurable c.blocks.meas hk g l) (optimal a b c hr hk hg he) hw
  have hj:=parent_deriv c.blocks.meas c.blocks.opt hw
  rw [tied a b c hr hk hg he] at hi
  have hh:=(hi.sub hj).const_mul ((Strip.L g l^4)⁻¹)
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  simp only [Pi.sub_apply,mark_trial a b c hv δ hr hk hg,inv_mul_cancel_left₀ (pow_pos hp 4).ne',sub_self,mul_zero] at hh
  exact hh

theorem same_mean : Tree.M (event k)=Tree.M (event (residual g l)) := by
  let F:=residual g l
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  have hq:=tpos a.term.sel
  have hf:Measurable F:=residual_meas (child_gap a c.blocks).1 a.flat.meas
  have hz:=null_deriv a b c hr hk hg he (Bounded.const 0) 1
  simp only [show ∀ x:ℝ,weight (fun _=>0) x=1 from fun _=>funext fun z=>by simp [weight],
    integral_zero,one_mul,zero_sub] at hz
  let K := -(t g/Strip.L g l)
  have eq (x:ℝ): score k (1-(r:ℝ)+x*K) 1-score F (1-(r:ℝ)+x*K) 1 =
      x*(K*(Tree.M (event k)-Tree.M (event F))) := by
    rw [score,score,moment_plain hk,moment_plain hf,Split.plain hk,Split.plain hf]
    simp only [Pi.one_apply,integral_const,probReal_univ,one_smul]
    unfold WeightedLayer.value at he
    unfold F
    linarith only [he]
  have hw : HasDerivAt (fun x:ℝ=>x*(K*(Tree.M (event k)-Tree.M (event F)))) 0 0 := by
    simp_rw [←eq];exact hz
  have hh:=((hasDerivAt_id' (0:ℝ)).mul_const (K*(Tree.M (event k)-Tree.M (event F)))).unique hw
  rw [one_mul] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (div_pos hq hp).ne'))

#print axioms same_mean

end Colouring.Continuum.Residual.Arms.Swap.Lifting
