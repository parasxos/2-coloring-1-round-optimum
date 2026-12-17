module

public import SharpEdgeLayer

@[expose] public section


/-! P06–P08. Approach the upper label at a regular second rank.
The only error added to the positive part is the scalar degree
difference. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

def edgeCost (f : Rule) (d : ℝ) := ∫ z, max (inverseTrace f z - d) 0

lemma edgeCost_int (f : Rule) (d : ℝ) :
    Integrable (fun z => max (inverseTrace f z - d) 0) volume :=
  ((inverse_integrable f).sub (integrable_const _)).sup (integrable_const _)

theorem edge_limit (hf : Measurable f) (ha : Alternating f)
    (ho : Optimal 0 (flipOuter f)) (v : I) :
    ∀ᵐ j, shortArea (flipOuter f) v - (v:ℝ)*(1 - inverseTrace (flipOuter f) j) ≤
      edgeCost f (1 - inverseTrace (flipOuter f) j) := by
  let g := flipOuter f
  have hm : Optimal (2-2*1) g := by rw [mul_one,sub_self]; exact ho
  have he := incoming_of_ordered (flipOuter_meas hf) hm
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,volume.ae_ne (1:I),
    in_high_limit (flipOuter_meas hf) (flipOuter_alt ha)] with j hj hj' hd
  obtain ⟨t,hp,ht,hu⟩ := Action.sample_high hj
  let e := 1 - inverseTrace g j
  let D := fun n => (outDeg f (t n,j):ℝ)
  let C := (1-∫ z, inverseTrace f z)
  have he₀ : Tendsto D atTop (𝓝 e) := hd t hp ht
  have h₁ : Tendsto (fun n => shortArea g v-(v:ℝ)*D n) atTop
      (𝓝 (shortArea g v-(v:ℝ)*e)) := tendsto_const_nhds.sub (he₀.const_mul (v:ℝ))
  have h₂ : Tendsto (fun n => edgeCost f e+|D n-e|+C-TopAxis.charge f (t n)) atTop
      (𝓝 (edgeCost f e)) := by
    have hc := TopAxis.lim_charge hf ha hp ht
    have hv := (((he₀.sub_const e).abs.const_add (edgeCost f e)).add_const C).sub hc
    simpa only [C,sub_self,abs_zero,add_zero,add_sub_cancel_right] using hv
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro n
  let m := fun z => max (inverseTrace f z - e) 0 + |D n-e|
  have im : Integrable m volume := (edgeCost_int f e).add (integrable_const _)
  have hm₀ : ∀ᵐ z, 0 ≤ m z ∧ inverseTrace f z - D n ≤ m z := by
    filter_upwards with z
    constructor
    · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
    · unfold m
      linarith only [le_max_left (inverseTrace f z-e) 0,neg_le_abs (D n-e)]
  have he := edge_trial hf ha v im hm₀ (hp n) (lt_of_le_of_ne j.2.2 hj') (hu n)
  unfold m at he
  rw [integral_add (edgeCost_int f e) (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  exact he

#print axioms edge_limit
end Colouring.Continuum
