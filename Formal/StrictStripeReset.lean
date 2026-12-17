module

public import StrictStripeFields

@[expose] public section


/-! A03. Reset all pairs at one mark with predecessor below the
chosen cut. The remaining free decisions can be optimized afterwards. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian

variable {f : Rule} {L C R : Table}
def pairVal (f : Rule) (L C R : Table) (b : I) :=
  row C b + col R b - col R b * row C b -
    (∫ x, N f x b * R (x,b)) - (∫ z, C (b,z) * row L z)

lemma pair_bd (hf : Measurable f) (hl : Bit L) (hc : Bit C) (hr : Bit R) :
    Bounded (pairVal f L C R) :=
  ((((row_bd hc).add (col_bd hr)).sub ((col_bd hr).mul (row_bd hc))).sub
    (((N_bd hf).mul hr.bd).comp measurable_swap).row).sub
      (hc.bd.mul ((row_bd hl).comp measurable_snd)).row

lemma score_pair (hf : Measurable f) (hl : Bit L) (hc : Bit C) (hr : Bit R) :
    score f L C R = ((∫ p, L p) - hit L (bits f)) + (∫ b, pairVal f L C R b) := by
  have he : hit C (fun p => L p.2) = ∫ b, ∫ z, C (b,z) * row L z := by
    rw [hit_row hc (hl.bd.comp measurable_snd)]
    exact integral_prod _ (hc.bd.mul ((row_bd hl).comp measurable_snd)).int
  have hl' : (∫ p : T, bits f p * R p.2) = ∫ b, ∫ x, N f x b * R (x,b) :=
    (right_charge hf hr).trans (integral_prod_symm _ ((N_bd hf).mul hr.bd).int)
  have hc' : (∫ p, C p) = ∫ b, row C b := integral_prod _ hc.bd.int
  have hr' : (∫ p, R p) = ∫ b, col R b := integral_prod_symm _ hr.bd.int
  have i₁ := (row_bd hc).add (col_bd hr)
  have i₂ := (col_bd hr).mul (row_bd hc)
  have i₃ := (((N_bd hf).mul hr.bd).comp measurable_swap).row
  have i₄ := (hc.bd.mul ((row_bd hl).comp measurable_snd)).row
  rw [score,he,hl',hc',hr',hit_both hr hc]
  unfold pairVal
  erw [integral_sub ((i₁.sub i₂).sub i₃).int i₄.int,integral_sub (i₁.sub i₂).int i₃.int,
    integral_sub i₁.int i₂.int,integral_add (row_bd hc).int (col_bd hr).int]
  ring!

def base (f : Rule) (b : I) := 1-∫ x, N f x b
def excess (f : Rule) (b y : I) := K f b y - base f b
def resetC (C : Table) (t : I) : Table := fun p => if p.1<t then 0 else C p
def resetR (R : Table) (t : I) : Table := fun p => if p.2<t then 1 else R p

open Classical in
lemma choose_bit (hl : Bit L) {S : Set Pair} (hs : MeasurableSet S) {c : ℝ} (hb : c=0 ∨ c=1) :
    Bit (S.piecewise (fun _ => c) L) := by
  have he (p : Pair) : S.piecewise (fun _ => c) L p = 0 ∨ S.piecewise (fun _ => c) L p = 1 := by
    by_cases h : p ∈ S
    · simpa only [piecewise_eq_of_mem _ _ _ h] using hb
    simpa only [piecewise_eq_of_notMem _ _ _ h] using hl.bit p
  refine ⟨Bounded.unit (measurable_const.piecewise hs hl.bd.meas) ?_,he⟩
  intro p
  rcases he p with e|e <;> simp [e]

lemma resetC_bit (hc : Bit C) (t : I) : Bit (resetC C t) := by
  have h := choose_bit hc (measurableSet_lt measurable_fst (measurable_const (a:=t)))
    (c:=0) (Or.inl rfl)
  convert h using 1
  funext p
  simp only [resetC,piecewise,mem_ofPred_eq]

lemma resetR_bit (hr : Bit R) (t : I) : Bit (resetR R t) := by
  have h := choose_bit hr (measurableSet_lt measurable_snd (measurable_const (a:=t)))
    (c:=1) (Or.inr rfl)
  convert h using 1
  funext p
  simp only [resetR,piecewise,mem_ofPred_eq]

lemma reset_cost (hf : Measurable f) (y t : I) :
    score f (left f y) (center f y) (right f y) -
    score f (left f y) (resetC (center f y) t) (resetR (right f y) t) =
    ∫ b in Iio t, excess f b y := by
  have l := left_bit hf y
  have c := center_bit hf y
  have r := right_bit hf y
  have c' := resetC_bit c t
  have r' := resetR_bit r t
  rw [score_pair hf l c r,score_pair hf l c' r',add_sub_add_left_eq_sub,
    ← integral_sub (pair_bd hf l c r).int (pair_bd hf l c' r').int,
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with b
  by_cases hb : b < t
  · have h₁ : pairVal f (left f y) (center f y) (right f y) b = K f b y := by
      have l' (z : I) : row (left f y) z = D f y z := Collapse.int_out hf (y,z)
      have c₀ : row (center f y) b = D f b y := Collapse.int_out hf (b,y)
      have r₀ : col (right f y) b = N f b y := Collapse.int_in hf (b,y)
      have xeq (x : I) : N f x b * right f y (x,b) =
          W (flipOuter f) y b x * D (flipOuter f) b x := mul_comm _ _
      simp only [pairVal,c₀,r₀,l',xeq,K,charge,center]
      ring
    rw [indicator_of_mem (show b ∈ Iio t from hb),h₁]
    simp [pairVal,col,row,resetR,resetC,hb,excess,base]
  rw [indicator_of_notMem (show b ∉ Iio t from hb)]
  simp [pairVal,col,row,resetR,resetC,hb]

#print axioms reset_cost
end Colouring.Continuum.Stripe
