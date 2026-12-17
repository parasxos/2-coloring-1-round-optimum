module

public import StripMerge

@[expose] public section


/-! A07. The positive gain of joining a marked singleton to the
adjacent pure block. All statements are for arbitrary real widths. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

variable {r d : I}
structure Border (a : Marker) (g h : Rule) (r d : I) : Prop where
  right : ∀ᵐ i, i ∈ Ioo d r → ∀ᵐ z, a.right (z,i) = tailBit r z
  center : ∀ᵐ i, i ∈ Ioo d r → ∀ᵐ z, a.center (i,z) = tailBit (lowerCut (flipOuter g)) z
  high : ∀ᵐ i, i ∈ Ioo d r → ∀ᵐ z, z ∈ Ioo (lowerCut g) r →
    N h z i = 1-q g+Split.tail g 1 z
  low : ∀ᵐ z, z ∈ Ioo (lowerCut (flipOuter g)) d →
    Stripe.row a.left z = 1-t g+Split.tail (flipOuter g) 1 z

lemma above (x : I) : Ioi x = Ioc x (1:I) := by ext y; exact (and_iff_left y.2.2).symm
lemma above_parts {F : I → ℝ} (hf : Integrable F volume) {x y : I} (hx : x ≤ y) :
    (∫ z in Ioi x, F z) = (∫ z in Ioo x y, F z)+(∫ z in Ioi y, F z) := by
  rw [above,above,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    split_interval hf hx y.2.2]

lemma adjustment {F G : I → ℝ} (hf : Integrable F volume) {x y : I} (hx : x ≤ y)
    (hu : ∀ᵐ z, z ∈ Ioo x y → F z = 1-(x:ℝ)+G z) (k : ℝ) :
    (∫ z in Ioi x, F z) = (∫ z in Ioi y, F z)+
      ((y:ℝ)-x)*(1-(x:ℝ)+k)-(∫ z in Ioo x y, k-G z) := by
  have he : (∫ z in Ioo x y, k-G z) =
      ∫ z in Ioo x y, (1-(x:ℝ)+k)-F z := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hu] with z hz h
    rw [hz h];ring
  rw [he,integral_sub (integrable_const _) hf.integrableOn,setIntegral_const,smul_eq_mul,
    massIoo hx,above_parts hf hx]
  ring

lemma better (c : Endpoint f g e X s m) (hh : Measurable h)
    (hd : σ (firstLow f) ≤ d) (hr : d ≤ r) (q₀ : a.Border g h r d) :
    ∀ᵐ i, i ∈ Ioo d r →
    Stripe.pairVal h a.left (a.join g d r).center (a.join g d r).right i -
      Stripe.pairVal h a.left a.center a.right i = -Split.adjust g r d 1 := by
  filter_upwards [q₀.right,q₀.center,q₀.high] with i hi hc hn he
  have hl := Split.gap c hd
  have hi' : Integrable (fun z => N h z i) volume :=
    ((N_bd hh).comp (measurable_id.prodMk measurable_const)).int
  have h₁ := adjustment hi' (hl.le.trans hr) (hn he) (Split.base g 1)
  have h₂ := adjustment (Stripe.row_bd a.bl).int ((Layer.order c).trans hl).le q₀.low (Split.base g 1)
  rw [a.join_pay hh g he,a.pair_pay (v:=a) hh (hi he) (hc he),payoff,payoff,h₁,h₂,Split.adjust]
  simp only [Pi.one_apply,one_mul,Split.base_one,u,t,q]
  ring

theorem join_gain (c : Endpoint f g e X s m) (hh : Measurable h)
    (hd : σ (firstLow f) ≤ d) (hr : d ≤ r) (q₀ : a.Border g h r d) :
    (a.join g d r).value h-a.value h =
      ((r:ℝ)-d)*(u f*(q f-t f-((r:ℝ)-d))+area (flipOuter f)-area f) := by
  have hp := a.better c hh hd hr q₀
  let d₁ := a.join g d r
  have he : (fun i => Stripe.pairVal h a.left d₁.center d₁.right i -
      Stripe.pairVal h a.left a.center a.right i) =ᵐ[volume]
        (Ioo d r).indicator (fun _ => -Split.adjust g r d 1) := by
    filter_upwards [hp] with i hi
    by_cases hI : i ∈ Ioo d r
    · rw [indicator_of_mem hI]; exact hi hI
    rw [indicator_of_notMem hI,a.join_idle h g hI,sub_self]
  rw [value,value,Stripe.score_pair hh d₁.bl d₁.bc d₁.br,Stripe.score_pair hh a.bl a.bc a.br]
  change ((∫ v, a.left v) - Stripe.hit a.left (bits h) + (∫ i, Stripe.pairVal h a.left d₁.center d₁.right i)) - _ = _
  rw [add_sub_add_left_eq_sub,← integral_sub (Stripe.pair_bd hh a.bl d₁.bc d₁.br).int
    (Stripe.pair_bd hh a.bl a.bc a.br).int,integral_congr_ae he,
    integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,massIoo hr,
    Split.adjust_one c hd hr]
  ring

#print axioms join_gain
end Marker
end Colouring.Continuum.Strip
