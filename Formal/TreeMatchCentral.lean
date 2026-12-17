module

public import TreeMatchInitial
public import TreeMatchScale
public import TreeMatchRepeat

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d:ℝ} {X:Set I} {H:Set Pair}

open Localize.Match (base lower increment)

open Step (cut endT rev shape)
variable {r:I}


variable (p:Step.Pins f r) {k F s:ℝ} (hs:0<s) (hk:s*(1-(r:ℝ))=k)
  (hf:s*(t f-r)=F) (hD:s*(q f-t f)=D) (hA:s^2*WeightedLayer.total f=A)
include p hs hk hf hD hA

lemma starting_score :
    s^4*Step.priceAt f (Ioi r) (1-(r:ℝ)) =
    price (s.toNNReal • law f) (rev f) (k-2*F)+lower k F D A := by
  have he:k-2*F=s*((1-t f)-(t f-r)):=by linarith only [hk,hf]
  rw [he,price_scale _ _ _ hs.le,from_volume,p.first_complement,
    ←hk,←hf,←hD,←hA,lower]
  ring

lemma starting_core :
    Core (s.toNNReal • law f) (rev f) (gapRanks f) (initialGate f) (k-F) D A := by
  have he:k-F=s*(1-t f):=by linarith only [hk,hf]
  rw [he,←hD,←hA]
  exact (high_start p).scale hs.le

theorem extended {g:Rule} (b:Selected g) (hd:0≤d) (n:ℕ) :
    let x:=(n:ℝ)*d
    let K:=k-2*F-D
    (s^4*Step.priceAt f (Ioi r) (1-(r:ℝ))-Localize.Match.base k K)-
      x*(F*A+x*A/2+K*D^2/4)+x*d*((K*D-A)/2-K*d/3) ≤
      ((3+Sharp.κ₀)/8)*(k+2*x)^4-Localize.Match.base (k+2*x) K := by
  have hu:0≤F:=hf ▸ mul_nonneg hs.le (sub_nonneg.mpr p.state.right.le)
  have he:=upper_growth b (starting_core p hs hk hf hD hA) hu hd n
  dsimp only at he ⊢
  rw [starting_score p hs hk hf hD hA]
  unfold growth at he
  linarith only [he]

#print axioms extended

end Colouring.Continuum.Residual.Arms.Insert

