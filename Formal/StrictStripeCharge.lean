module

public import StrictStripeIntegral

@[expose] public section


/-! A04. Rational lower bound on the ordered charge, and its strict
incompatibility with the price of an active pair. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian Child
variable {f : Rule} {q w v b y : I}

lemma balance_formula (hf : Measurable f) :
    (∫ v in Ioc start 1, balance f q w b y v) =
    0.3*(D f b y-((q:ℝ)-w))-0.045 -
    (∫ v in Ioc start 1, kept f b y v) - 10*(∫ v in Ioc start 1, paid f w y v) -
    3.7*0.0006125-0.3*0.0188 := by
  let c := D f b y-((q:ℝ)-w)
  have i₁ := (Bounded.const c).add id_bd
  have i₂ := i₁.sub (Bounded.const 1)
  have i₃ := i₂.sub (kept_bd hf b y)
  have i₄ := (Bounded.const 10).mul (paid_bd hf w y)
  have i₅ := (Bounded.const 3.7).mul toll_bd
  unfold balance
  erw [integral_sub ((i₃.sub i₄).sub i₅).int.integrableOn (integrable_const _),
    integral_sub (i₃.sub i₄).int.integrableOn i₅.int.integrableOn,
    integral_sub i₃.int.integrableOn i₄.int.integrableOn,
    integral_sub i₂.int.integrableOn (kept_bd hf b y).int.integrableOn,
    integral_sub i₁.int.integrableOn (integrable_const _),
    integral_add (integrable_const _) id_bd.int.integrableOn,integral_const_mul,
    integral_const_mul,toll_sum,id_window start.2.2]
  simp only [setIntegral_const,smul_eq_mul,strip_mass (show start ≤ 1 from start.2.2),c]
  norm_num [start]
  <;> ring

theorem charge_floor (hf : Measurable f) (ha : Alternating f)
    (hw : 0.365 < (w:ℝ)) (hwq : w ≤ q) (hq : (q:ℝ)<0.375)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ))
    (hd : D f b y ≤ 1-(w:ℝ)) :
    0.3*(D f b y-((q:ℝ)-w))-0.045 -
    10*(∫ p, profit f y w p) - 3.7*0.0006125-0.3*0.0188 -
    730*highLoss f q (1-2*(q:ℝ)) ≤ charge f b y := by
  have he := balance_sum hf ha hw hwq hq hu hd
  rw [balance_formula hf] at he
  have h₁ : (∫ v in Ioc start 1, kept f b y v) ≤ charge f b y :=
    (setIntegral_le_integral (kept_bd hf b y).int
      (Eventually.of_forall (kept_pos f b y))).trans_eq (kept_charge hf b y)
  have h₂ : (∫ v in Ioc start 1, paid f w y v) ≤ ∫ p, profit f y w p :=
    (setIntegral_le_integral (paid_bd hf w y).int (Eventually.of_forall (paid_pos f w y))).trans_eq
      (integral_prod_symm _ (profit_bd hf y w).int).symm
  linarith only [he,h₁,h₂]

private lemma impossible {Y w : ℝ} (hw : 0.365<w) (h₁ : w≤Y) (h₂ : Y≤1-w) :
    w*(Y-w)+(Y-w)^2/4 < 0.3*Y-0.073 := by
  have h₃ : 0 ≤ 1-2*w := by linarith
  linarith only [mul_nonneg (show 0 ≤ w-0.3 by linarith) (sub_nonneg.mpr h₂),
    pow_le_pow_left₀ (sub_nonneg.mpr h₁) (show Y-w ≤ 1-2*w by linarith only [h₂]) 2,
    sq_nonneg (w-0.365),hw]

theorem inactive (hf : Measurable f) (ha : Alternating f)
    (hw : 0.365 < (w:ℝ)) (hwq : w ≤ q) (hq : (q:ℝ)<0.375)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ))
    (hgap : (q:ℝ)-w ≤ 0.003) (hloss : highLoss f q (1-2*(q:ℝ)) ≤ 0.0000078)
    (hcost : (∫ p, profit f y w p) ≤ 0.00125)
    (hl : (w:ℝ) ≤ D f b y) (hd : D f b y ≤ 1-(w:ℝ))
    (hp : charge f b y ≤ w*(D f b y-w)+(D f b y-w)^2/4) : False := by
  linarith only [impossible hw hl hd,hp,charge_floor hf ha hw hwq hq hu hd,hgap,hloss,hcost]

#print axioms inactive
end Colouring.Continuum.Stripe
