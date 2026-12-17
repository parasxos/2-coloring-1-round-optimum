module

public import StrictKernelSlots

@[expose] public section


/-! Exact polarized Hessian on arbitrary bounded measurable directions. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open Collapse
variable {f : Rule} {g k : I → ℝ}

lemma weighted_int (hf : Measurable f) (hg : Bounded g) (hk : Bounded k) :
    Integrable (fun p : P => g p.1*k p.2*term f p) volume :=
  (((hg.comp measurable_fst).mul (hk.comp measurable_snd)).mul (term_bd hf)).int

private lemma symmetrize (hf : Measurable f) (hg : Bounded g) (hk : Bounded k) :
    (∫ p : P, g p.1 * k p.2 * term f p) + (∫ p : P, k p.1 * g p.2 * term f p) =
      ∫ p : P, g p.1 * k p.2 * kernel f p.1 p.2 := by
  have h : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have eq := integral_prod_swap (μ:=volume) (ν:=volume) (fun p : P => k p.1*g p.2*term f p)
  erw [← eq,← integral_add (weighted_int hf hg hk)
    (h.integrable_comp_of_integrable (weighted_int hf hk hg))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_apply,term,kernel,Prod.swap]
  ring

theorem kernel_quad (hf : Measurable f) (hg : Tree.Direction g) :
    2*Tree.quadratic 1 (event f) g = ∫ p : I×I, g p.1 * g p.2 * kernel f p.1 p.2 := by
  have h : Bounded g := ⟨hg.meas,hg.bdd⟩
  rw [two_mul,terms hf h,symmetrize hf h h]

theorem kernel_polar (hf : Measurable f) (hg : Tree.Direction g) (hk : Tree.Direction k) :
    2*Tree.polar 1 (event f) g k = ∫ p : I×I, g p.1 * k p.2 * kernel f p.1 p.2 := by
  have a : Bounded g := ⟨hg.meas,hg.bdd⟩
  have b : Bounded k := ⟨hk.meas,hk.bdd⟩
  have c : Bounded (g+k) := a.add b
  rw [Tree.polar,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),terms hf c,terms hf a,terms hf b,
    ← symmetrize hf a b,← integral_sub (weighted_int hf c c) (weighted_int hf a a)]
  erw [← integral_sub ((weighted_int hf c c).sub (weighted_int hf a a)) (weighted_int hf b b),
    ← integral_add (weighted_int hf a b) (weighted_int hf b a)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

#print axioms kernel_quad
#print axioms kernel_polar
end Colouring.Continuum.Hessian
