module

public import SharpKernelDiscriminant

@[expose] public section


/-! The two representatives have identical lower-interval integrals.
Intervals arbitrarily close to the short cut suffice. Monotonicity
then gives bounds at every interior point without diagonal limits. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

variable {f g : Rule} {e X s m : I}

private lemma trace_mass_eq (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hg : Measurable g) (ha' : Alternating g) (h' : Minimal 0 g)
    (he : lowerCut g = lowerCut f) (hr : ∀ᵐ x, upperTrace g x = upperTrace f x) :
    area g = area f := by
  rw [area,area,he]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [width_trace hf ha h,width_trace hg ha' h',hr] with x hx hx' he'
  intro hs
  rw [hx hs,hx' (he.symm ▸ hs),he',q,q,he]

private lemma trace_transfer (ha : Alternating g) (hr : ∀ᵐ x, upperTrace g x = upperTrace f x)
    {t : I} {c : ℝ} (hc : ∀ x, x<t → (upperTrace f x:ℝ) ≤ c) :
    ∀ x, x<t → (upperTrace g x:ℝ) ≤ c := by
  intro x hx
  obtain ⟨z,hz,hz',he⟩ := regular_between x.2.1 (show (x:ℝ)<t from hx) t.2.2 hr
  exact le_trans (show (upperTrace g x:ℝ) ≤ upperTrace f z from
    (upperTrace_mono ha (show x ≤ z from hz.le)).trans_eq he) (hc _ hz')

namespace EndTrial
variable (a : EndTrial f g e X s m)
include a

lemma area_left : area g = area f := trace_mass_eq a.active.sel.meas a.active.sel.alt
  a.active.sel.min a.term.sel.meas a.term.sel.alt a.term.sel.min a.left a.trace

lemma area_right : area (flipOuter g) = area (flipOuter f) :=
  trace_mass_eq (flipOuter_meas a.active.sel.meas) (flipOuter_alt a.active.sel.alt)
    (flipOuter_minimal a.active.sel.meas a.active.sel.min) (flipOuter_meas a.term.sel.meas)
    (flipOuter_alt a.term.sel.alt) (flipOuter_minimal a.term.sel.meas a.term.sel.min) a.right a.dual

lemma flat : FlatLow g s := by
  let c := a.term.sel
  refine ⟨c.meas,c.alt,c.min,a.init.pos,a.init.low.trans c.orient,a.init.low,?_,?_,?_,
    a.init.flat.mono fun _ h hh => (h hh).1,a.init.flat.mono fun _ h hh => (h hh).2⟩
  · have hh := upos c
    unfold u t q at hh
    linarith only [hh]
  · rw [a.left,a.right]
    exact trace_transfer c.alt a.trace a.active.proj.caps.1
  rw [a.left,a.right]
  exact trace_transfer (flipOuter_alt c.alt) a.dual a.active.proj.caps.2

lemma u_eq : u g = u f := by rw [u,u,a.q_eq,a.t_eq]

end EndTrial

def hessianCost (f : Rule) := 3*(j f+H f)-endGain f

namespace Endpoint
variable (a : Endpoint f g e X s m)
include a

theorem interval (hm : highMixed g s m) {α β : ℝ}
    (hα : ∀ᵐ x, x<lowerCut (flipOuter g) → rowCost g x ≤ α * V g x)
    (hβ : ∀ᵐ x, x<lowerCut (flipOuter g) →
      rowCost (flipOuter g) x ≤ β * V (flipOuter g) x)
    {x y : I} (hx : x < lowerCut (flipOuter f)) (hy : y < lowerCut (flipOuter f)) :
    ∃ r v : ℝ, 0 ≤ r ∧ 0 ≤ v ∧ V (flipOuter f) x ≤ r ∧ V f y ≤ v ∧
      max ((q f-bCut f-α)*v+(t f+bCut f-β)*r-(t f+bCut f)*(upperCut f-q f)) 0 ^ 2 ≤
        4*hessianCost f*(r*v+α*v+β*r) := by
  let S := Ioo (max x y) (lowerCut (flipOuter f))
  have hl : Law S (uniform S) := interval_law (max_lt hx hy) subset_rfl
  have hh : S ⊆ Iio (lowerCut (flipOuter g)) := by rw [a.right]; exact Ioo_subset_Iio_self
  have he : Tree.quadratic 1 (event g) (endWeight s) = (s:ℝ)^2 * (-hessianCost f) := by
    rw [a.quad,hessianCost,neg_sub]
  have h := mixed_discriminant a.flat a.init hm a.sm (hl.enlarge hh) hα hβ he
  dsimp only at h
  rw [a.t_eq,a.q_eq,a.b_eq,a.upper] at h
  refine ⟨_,_,avg_V_pos a.flat.flip.alt hl,avg_V_pos a.flat.alt hl,?_,?_,h⟩
  · apply hl.le_avg (V_bd a.flat.flip.alt).int
    filter_upwards [a.trace] with z hz
    intro hs
    have hu := V_mono (flipOuter_alt a.active.sel.alt) (max_lt_iff.mp hs.1).1.le
    change V (flipOuter f) x ≤ (upperTrace g z:ℝ)-q g
    rw [hz,a.q_eq]
    exact hu
  apply hl.le_avg (V_bd a.flat.alt).int
  filter_upwards [a.dual] with z hz
  intro hs
  rw [V,V,hz,a.t_eq]
  exact V_mono a.active.sel.alt (max_lt_iff.mp hs.1).2.le

end Endpoint
#print axioms Endpoint.interval
end Colouring.Continuum
