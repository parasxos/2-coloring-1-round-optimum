module

public import TreeCollapse

@[expose] public section


/-!
F03. Remove the first-order term of a finite perturbation at the
original rule. The perturbation itself need not have small norm.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

abbrev W (g : I → ℝ) (x : I) := 1+g x

def density (g : I → ℝ) (x : T) := W g x.1*(W g x.2.1*W g x.2.2)
def linear₃ (g : I → ℝ) (x : T) := g x.1+g x.2.1+g x.2.2
def linear₄ (g : I → ℝ) (p : Tree.Quad) := g p.1 + linear₃ g p.2
def rem₃ (g : I → ℝ) (x : T) := density g x - 1 - linear₃ g x
def rem₄ (g : I → ℝ) (p : Tree.Quad) := power₄ (W g) p - 1 - linear₄ g p

variable {g : I → ℝ} {f : Rule} {τ : ℝ}

lemma bW (hg : Bounded g) : Bounded (W g) := (Bounded.const 1).add hg

lemma bdensity (hg : Bounded g) : Bounded (density g) :=
  ((bW hg).comp measurable_fst).mul (((bW hg).comp measurable_snd.fst).mul
    ((bW hg).comp measurable_snd.snd))

lemma bpower (hg : Bounded g) : Bounded (power₄ (W g)) :=
  ((bW hg).comp measurable_fst).mul ((bdensity hg).comp measurable_snd)

lemma blinear₃ (hg : Bounded g) : Bounded (linear₃ g) :=
  ((hg.comp measurable_fst).add (hg.comp measurable_snd.fst)).add (hg.comp measurable_snd.snd)

lemma blinear₄ (hg : Bounded g) : Bounded (linear₄ g) :=
  (hg.comp measurable_fst).add ((blinear₃ hg).comp measurable_snd)

lemma brem₃ (hg : Bounded g) : Bounded (rem₃ g) :=
  ((bdensity hg).sub (Bounded.const 1)).sub (blinear₃ hg)

lemma brem₄ (hg : Bounded g) : Bounded (rem₄ g) :=
  ((bpower hg).sub (Bounded.const 1)).sub (blinear₄ hg)

lemma centered (_hf : Measurable f) (τ : ℝ) (p : Tree.Quad) :
    payoff τ (event f) p = τ*bits f p.2 - coll f p - (τ*M (event f)-J (event f)) := by
  by_cases h : left p ∈ event f <;> by_cases e : p.2 ∈ event f <;>
    simp [payoff,bits,both,coll,indicator,h,e]

lemma bpayoff (hf : Measurable f) (τ : ℝ) : Bounded (payoff τ (event f)) := by
  rw [funext (centered hf τ)]
  exact (((Bounded.const τ).mul ((bbits hf).comp measurable_snd)).sub (bcoll hf)).sub
    (Bounded.const _)

lemma first_order (hf : Measurable f) (ho : Best τ (event f)) (hg : Bounded g) :
    (∫ p, linear₄ g p*payoff τ (event f) p) = 0 := by
  obtain ⟨_,hb⟩ := hg.bound
  have e := (ho.variations (event_meas hf) hg.meas hb).1
  have hm := ((blinear₄ hg).mul (bpayoff hf τ)).meas
  rw [← order4_pres.map_eq,integral_map order4_pres.aemeasurable hm.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards with x
  unfold linear₄ linear₃ oneSlot field order4
  simp only
  ring

lemma rem_zero (hg : Bounded g) (hz : (∫ x, g x) = 0) : (∫ p, rem₄ g p) = 0 := by
  have hw : (∫ x, W g x) = 1 := by
    unfold W
    rw [integral_add (integrable_const _) hg.int,hz,integral_const,probReal_univ,one_smul,add_zero]
  have hw' : (∫ p, power₄ (W g) p) = 1 := by
    change (∫ p : Tree.Quad, W g p.1*density g p.2) = 1
    rw [Measure.volume_eq_prod,integral_prod_mul (W g) (density g),hw,one_mul]
    unfold density
    rw [Measure.volume_eq_prod,integral_prod_mul (W g) (fun p : I × I => W g p.1 * W g p.2),
      hw,one_mul,Measure.volume_eq_prod,integral_prod_mul (W g) (W g),hw,one_mul]
  have hl : (∫ p, linear₄ g p) = 0 := by
    unfold linear₄
    rw [integral_add (hg.comp measurable_fst).int ((blinear₃ hg).comp measurable_snd).int,
      Measure.volume_eq_prod,integral_fun_fst,integral_fun_snd]
    unfold linear₃
    rw [integral_add ((hg.comp measurable_fst).add (hg.comp measurable_snd.fst)).int
      (hg.comp measurable_snd.snd).int,
      integral_add (hg.comp measurable_fst).int (hg.comp measurable_snd.fst).int]
    simp only [Measure.volume_eq_prod,integral_fun_fst g,
      integral_fun_snd (fun p : I × I => g p.1),integral_fun_snd (fun p : I × I => g p.2),
      integral_fun_snd g,hz,smul_zero,add_zero]
  unfold rem₄
  rw [integral_sub ((bpower hg).sub (Bounded.const 1)).int (blinear₄ hg).int,
    integral_sub (bpower hg).int (integrable_const _),hw',hl]
  simp

lemma remove_first (hf : Measurable f) (ho : Best τ (event f)) (hg : Bounded g)
    (hz : (∫ x, g x) = 0) :
    (∫ p, power₄ (W g) p*payoff τ (event f) p) =
      τ*(∫ x, rem₃ g x*bits f x) - ∫ p, rem₄ g p*coll f p := by
  let c := τ*M (event f) - J (event f)
  let a := fun x => rem₃ g x*bits f x
  let b := fun x => (density g x-1)*bits f x
  have ha : Bounded a := (brem₃ hg).mul (bbits hf)
  have hb : Bounded b := ((bdensity hg).sub (Bounded.const 1)).mul (bbits hf)
  have e₁ : (∫ p : Tree.Quad, a p.2 + g p.1*b p.2) = ∫ x, a x := by
    rw [integral_add (ha.comp measurable_snd).int (hg.int.mul_prod hb.int),
      Measure.volume_eq_prod,integral_prod_mul g b,hz,zero_mul,add_zero,integral_fun_snd]
    simp
  have e₂ (p : Tree.Quad) :
      power₄ (W g) p * payoff τ (event f) p =
        payoff τ (event f) p + linear₄ g p * payoff τ (event f) p +
          (τ*(a p.2 + g p.1*b p.2) - rem₄ g p*coll f p) - c*rem₄ g p := by
    rw [centered hf]
    unfold a b rem₃ rem₄ power₄ linear₄ density W c
    ring
  have ip := bpayoff hf τ
  have il := (blinear₄ hg).mul ip
  have ia := (Bounded.const τ).mul ((ha.comp (measurable_snd (α:=I))).add
    ((hg.comp measurable_fst).mul (hb.comp measurable_snd)))
  have ic := (brem₄ hg).mul (bcoll hf)
  simp_rw [e₂]
  rw [integral_sub ((ip.add il).add (ia.sub ic)).int ((brem₄ hg).int.const_mul _),
    integral_add (ip.add il).int (ia.sub ic).int,integral_add ip.int il.int,
    integral_sub ia.int ic.int,integral_const_mul,integral_const_mul,rem_zero hg hz,
    payoff_zero (event_meas hf),first_order hf ho hg,e₁]
  simp [a]

end Colouring.Continuum.Collapse
