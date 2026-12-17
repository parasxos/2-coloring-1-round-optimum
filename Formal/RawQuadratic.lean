module

public import RawEven
public import TreePairIntegral

@[expose] public section


/-! No regularity of the auxiliary rule beyond measurability is required. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

private lemma even_bound {τ z u v m j k e a b c d : ℝ} (he : 0 < e)
    (h : τ*(m-1/3)-j = 8*k*τ^4)
    (h₁ : τ*a-b ≤ τ*(1+e*z)^3/3+8*k*τ^4)
    (h₂ : τ*c-d ≤ τ*(1+ -e*z)^3/3+8*k*τ^4)
    (hm : a+c = 2*m+2*e^2*u) (hj : b+d = 2*j+2*e^2*v) :
    τ*u-v ≤ τ*z^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  linarith only [h,h₁,h₂,congrArg (τ * ·) hm,hj]

theorem marked_quadratic {τ : ℝ} {g : Rule} {s : I} (ht : 0 < τ)
    (hg : Measurable g)
    (he : τ*(M (event g)-1/3)-J (event g) = 8*gamma*τ^4)
    (h₃ : ∀ᵐ p : T, p.1 < s → p.2.2 < s → g p ≠ true)
    (h₄ : ∀ᵐ p : Tree.Quad, p.1 < s ∨ p.2.2.2 < s → p ∉ both (event g))
    {a c : I → I} (ha : Measurable a) (hc : Measurable c)
    (hp : ∀ᵐ p : T, p.2.1 < s → (p.1 < s → (g p = true ↔ a p.2.1 < p.2.2)) ∧
      (p.2.2 < s → (g p = true ↔ c p.2.1 < p.1)))
    (b : I → ℝ) (hb : Measurable b) (hB : ∃ B, ∀ i, |b i| ≤ B) (h₀ : ∀ i, s ≤ i → b i = 0) :
    let z := ∫ i,b i
    let A := ∫ i,b i*(1-(a i:ℝ))
    let C := ∫ i,b i*(1-(c i:ℝ))
    τ*z*(A+C)-A*C ≤ τ*z^2 := by
  obtain ⟨B,hB⟩ := hB
  have hi : Integrable b volume := Integrable.of_bound hb.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hs := signed_support (event_meas hg) ht hb hB
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).neg
  obtain ⟨e,he',h₁,h₂⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    ((hs.filter_mono nhdsWithin_le_nhds).and (hn.eventually hs))).exists
  have em := even_mean (event_meas hg) (s := s) h₃ hb hB h₀ e
  have ej := even_joint (event_meas hg) h₄ hb hB h₀ e
  rw [marked_mean ha hc hp hi h₀] at em
  rw [marked_joint ha hc hp hi h₀] at ej
  dsimp only
  rw [mul_assoc τ]
  exact even_bound he' he h₁ h₂ em ej
end Colouring.Continuum
#print axioms Colouring.Continuum.marked_quadratic
