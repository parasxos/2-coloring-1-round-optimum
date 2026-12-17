module

public import TreeStepEndDiff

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

variable {z:I}
namespace Delete
variable (d:Delete f r z)
include d


lemma upper_pay :
    priceAt (rev f) (cut f) (stop f r)-priceAt (rev f) (kept f z) (stop f r) ≤
      rem f r*(floor f-plateauLength (flipOuter f))*(span f r*stop f r)+
      span f r*(floor f-plateauLength (flipOuter f))*(floor f*stop f r)+
      (rem f r*(∫ x in cut f,priceTail f x))*span f r+
      span f r*rem f r*(rem f r*((start f:ℝ)-t f)) := by
  have hf:=rev_meas d.ready.fit.meas
  have hc:MeasurableSet (cut f):=measurableSet_Ioi
  have hk:MeasurableSet (kept f z):=measurableSet_Ioo
  have hz:MeasurableSet (Ioi z):=measurableSet_Ioi
  have hm:MeasurableSet (mid f):=measurableSet_Ioo
  have hh:MeasurableSet (high f z):=measurableSet_Ioo
  have h₁:=tile_bd hh hm (span f r*stop f r)
  have h₂:=tile_bd hz hm (floor f*stop f r)
  have hv:= (Bounded.const (rem f r)).mul (priceTail_bd d.ready.fit.alt)
  have h₃:=line_bd hc hz hv
  have h₄:=tile_bd hz hh (rem f r*((start f:ℝ)-t f))
  have hl:=window_bd hf hc (stop f r)
  have hr:=window_bd hf hk (stop f r)
  have he:=integral_mono_ae (hl.int.sub hr.int)
    (((h₁.add h₂).add h₃).int.add h₄.int) d.upper_diff
  erw [integral_sub hl.int hr.int,integral_add ((h₁.add h₂).add h₃).int h₄.int,
    integral_add (h₁.add h₂).int h₃.int,integral_add h₁.int h₂.int,
    window_int _ hc,window_int _ hk,tile_int hh hm,tile_int hz hm,line_int hc hz hv,
    tile_int hz hh,integral_const_mul,d.mass_high,d.mass_mid,mass_upper,d.len] at he
  exact he

theorem upper_price {g:Rule} (a:Selected g) {P:ℝ}
    (hp:∀ᵐ z:I,lowerCut f<z → tailWidth f z≤P) :
    let b:=plateauLength (flipOuter f)
    let w:=stop f r
    let A:=WeightedLayer.total f
    let F:=span f r
    let u:=b-F
    let x:=(start f:ℝ)-q f
    let p:=floor f
    let v:=1-q f
    priceAt (rev f) (cut f) w ≤ ((3+Sharp.κ₀)/8)*w^4+
      w*F*(p-b)*(w+b)+F*u*((q f-t f)*(v+u)-A+x*(P+u)) := by
  have h₀:=at_mass a (rev_meas d.ready.fit.meas)
    (show MeasurableSet (kept f z) from measurableSet_Ioo)
  rw [d.mass_kept] at h₀
  have hs:0≤ span f r:=sub_nonneg.mpr d.pins.state.right.le
  have he:=mul_le_mul_of_nonneg_right (tail_payment d.ready d.pins hp) (mul_nonneg hs d.rem_nn)
  have hc:=d.upper_pay
  dsimp only
  unfold stop rem floor at *
  linarith only [h₀,he,hc]

end Delete

theorem step_price {g:Rule} (a:Selected g) (d:Swap.Ready f r) (h:Pins f r)
    (hb:t f-r≤plateauLength (flipOuter f)) {P:ℝ}
    (hp:∀ᵐ z:I,lowerCut f<z → tailWidth f z≤P) :
    let k:=1-(r:ℝ)
    let b:=plateauLength (flipOuter f)
    let p:=1-t f
    let v:=1-q f
    let F:=t f-r
    let j:=q f-r
    let w:=p-F
    let A:=WeightedLayer.total f
    let x:=(start f:ℝ)-q f
    priceAt f (Ioi r) k ≤ ((3+Sharp.κ₀)/8)*w^4+
      F*(k^2*p+F*j*v-F*A+p^3)+w*F*(p-b)*(w+b)+
      F*(b-F)*((q f-t f)*(v+(b-F))-A+x*(P+(b-F))) := by
  have he : (top f:ℝ)≤1-span f r := by
    change t f-r≤1-(top f:ℝ) at hb
    unfold span;linarith only [hb]
  let z : I := ⟨1-span f r,(top f).2.1.trans he,sub_le_self _ (sub_nonneg.mpr h.state.right.le)⟩
  have hu : Delete f r z := ⟨h,d,he,sub_sub_cancel ..⟩
  have hh:=hu.upper_price a hp
  dsimp only at hh ⊢
  rw [h.first_complement]
  unfold cut stop span floor at hh
  linarith only [hh]

#print axioms step_price

end Colouring.Continuum.Residual.Arms.Step

