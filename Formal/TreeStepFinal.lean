module

public import TreeStepMap
public import SharpMatchCuts
public import SharpMatchStep
public import SharpJointFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


open Localize.Match (endBound)

set_option maxHeartbeats 600000 in
private lemma step_scaled (s q t r M b A P:ℝ) :
    let k:=1-r
    let j:=q-r
    let F:=t-r
    let w:=1-t-F
    s^4*(((3+Sharp.κ₀)/8)*w^4+
      F*(k^2*(1-t)+F*j*(1-q)-F*A+(1-t)^3)+w*F*(1-t-b)*(w+b)+
      F*(b-F)*((q-t)*(1-q+(b-F))-A+(M-q)*(P+(b-F))))=
      endBound (s*k) (s*F) (s*j) (s^2*A) (s*b) Sharp.κ₀
        ((s*k-s*j-s*(1-M))*(s*P+s*b-s*F)) := by
  dsimp only [endBound];ring

include a b c
theorem raw_pins (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hs:Lift.State (residual g l) r)
    (hx:∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) →
      WeightedLayer.rise (residual g l) x=0 ∧ WeightedLayer.rise (flipOuter (residual g l)) x=0)
    (ht:leftWidth g l-z g<rightWidth g l) :
    Step.Pins (residual g l) r := by
  have hw:=forward_scale a b c hp hr
  have ho:t (residual g l)<q (residual g l) := by
    apply lt_of_mul_lt_mul_left _ hw.dp.le
    linarith only [hw.left',hw.right',ht]
  refine Step.low_pins hs ho (div_pos (parameters a b c).hp hw.dp)
    (div_nonneg (mul_nonneg (d_pos a c).le (regime a b c).phase.pos.le) (sq_nonneg _))
    (low_test a b c hr) ?_ hx
  filter_upwards [(raw_low a b c hr).1] with x he h
  apply le_of_mul_le_mul_left _ hw.dp
  rw [mul_sub,hw.width,mul_div_cancel₀ _ hw.dp.ne']
  have hu:=he h
  unfold Localize.Child.K at hu
  linarith only [hu]

theorem step_bound (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hs:Lift.State (residual g l) r)
    (hd:Ready (residual g l) r) (hb:leftWidth g l-z g≤projR g l)
    (hx:∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) →
      WeightedLayer.rise (residual g l) x=0 ∧ WeightedLayer.rise (flipOuter (residual g l)) x=0)
    (ht:leftWidth g l-z g<rightWidth g l) :
    md g h l ≤ endBound (1-z g) (leftWidth g l-z g) (rightWidth g l)
      (costA g l) (projR g l) Sharp.κ₀ ((1-z g-rightWidth g l-projL g l)*
        (leftWidth g l+y g l+z g*(y g l+z g)/(leftWidth g l-z g)+projR g l-(leftWidth g l-z g))) := by
  have hw:=forward_scale a b c hp hr
  have hv:=raw_pins a b c hp hr hs hx ht
  have hh:t (residual g l)-r≤plateauLength (flipOuter (residual g l)) := by
    apply le_of_mul_le_mul_left _ hw.dp
    rw [hw.left',hw.plate];exact hb
  have hc:costB g l=0:=by
    rw [←hw.dual,total_flat (hx.mono fun _ h h' => (h h').2),mul_zero]
  have he:=Step.step_price a.term.sel hd hv hh (width_caps a b c).1
  rw [retained_price a c hr]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hw.dp.le 4)).trans_eq ?_
  rw [step_scaled,(shifted a b c hr).2.2,hw.left',hw.right',hw.area,hw.plate,
    mul_div_cancel₀ _ hw.dp.ne',pLeft,hc,zero_add]

#print axioms raw_pins
#print axioms step_bound

end Colouring.Continuum.Residual.Arms.Swap

