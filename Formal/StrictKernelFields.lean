module

public import StrictKernelIntegrals

@[expose] public section


/-! Conditional integrals of the payoff at two fixed positions.
The three pairs involving the first slot supply the mass multiplier. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open Collapse
variable {f : Rule}

def raw (f : Rule) (a b c d : I) := W f b c d - W f a b c * W f b c d - value f

lemma raw_bd (hf : Measurable f) :
    Bounded (fun p : Tree.Quad => raw f p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (((bbits hf).comp measurable_snd).sub (bcoll hf)).sub (Bounded.const _)

lemma raw_pay (f : Rule) (p : Tree.Quad) :
    raw f p.1 p.2.1 p.2.2.1 p.2.2.2 = Tree.payoff 1 (event f) p := by
  rcases p with ⟨a,b,c,d⟩
  cases h₁ : f (a,b,c) <;> cases h₂ : f (b,c,d) <;>
    simp [raw,W,value,bits,event,Tree.payoff,Tree.both,Tree.left,indicator,h₁,h₂]

private lemma raw_int {a b c d : I × I → I}
    (hf : Measurable f) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) :
    (∫ p, raw f (a p) (b p) (c p) (d p)) =
    (∫ p, W f (b p) (c p) (d p)) -
      (∫ p, W f (a p) (b p) (c p) * W f (b p) (c p) (d p)) - value f := by
  have u := (bbits hf).comp (hb.prodMk (hc.prodMk hd))
  have v := ((bbits hf).comp (ha.prodMk (hb.prodMk hc))).mul u
  unfold raw
  erw [integral_sub (u.sub v).int (integrable_const _),integral_sub u.int v.int,
    integral_const,probReal_univ,one_smul]
  rfl

def C₁ (f : Rule) (x y : I) := ∫ z, W f x z y * D f z y
def C₂ (f : Rule) (x y : I) := ∫ z, W f x z y * N f x z

lemma raw₀₁ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f x y p.1 p.2) =
    (∫ z, D f y z) - charge f x y - value f := by
  rw [raw_int (a:=fun _ => x) (b:=fun _ => y) hf measurable_const measurable_const
    measurable_fst measurable_snd]
  have h : Bounded (fun p : I × I => W f y p.1 p.2) :=
    (bbits hf).comp (measurable_const.prodMk measurable_id)
  have g : Bounded (fun p : I × I => W f x y p.1) :=
    (bbits hf).comp (by fun_prop)
  erw [Measure.volume_eq_prod,integral_prod _ h.int,integral_prod _ (g.mul h).int]
  simp only [W,integral_const_mul,int_out hf (y,_)]
  rfl

lemma raw₀₂ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f x p.1 y p.2) =
    (∫ z, D f z y) - C₁ f x y - value f := by
  rw [raw_int (a:=fun _ => x) (c:=fun _ => y) hf measurable_const measurable_fst
    measurable_const measurable_snd]
  have h : Bounded (fun p : I × I => W f p.1 y p.2) := (bbits hf).comp (by fun_prop)
  have g : Bounded (fun p : I × I => W f x p.1 y) := (bbits hf).comp (by fun_prop)
  erw [Measure.volume_eq_prod,integral_prod _ h.int,integral_prod _ (g.mul h).int]
  simp only [W,integral_const_mul,int_out hf (_,y)]
  rfl

lemma raw₀₃ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f x p.1 p.2 y) =
    (∫ z, N f z y) - outer f x y - value f := by
  rw [raw_int (a:=fun _ => x) (d:=fun _ => y) hf measurable_const measurable_fst
    measurable_snd measurable_const]
  have h : Bounded (fun p : I × I => W f p.1 p.2 y) := (bbits hf).comp (by fun_prop)
  erw [Measure.volume_eq_prod,integral_prod_symm _ h.int]
  simp only [W,int_in hf (_,y)]
  rfl

lemma raw₁₂ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f p.1 x y p.2) =
    D f x y - N f x y * D f x y - value f := by
  rw [raw_int (b:=fun _ => x) (c:=fun _ => y) hf measurable_fst measurable_const
    measurable_const measurable_snd,Measure.volume_eq_prod,
    integral_prod_mul (fun a => W f a x y) (fun d => W f x y d),
    integral_fun_snd]
  simp only [W,int_in hf (x,y),int_out hf (x,y),probReal_univ,one_smul]
  rfl

lemma raw₁₃ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f p.1 x p.2 y) =
    (∫ z, W f x z y) - C₂ f x y - value f := by
  rw [raw_int (b:=fun _ => x) (d:=fun _ => y) hf measurable_fst measurable_const
    measurable_snd measurable_const]
  have h : Bounded (fun p : I × I => W f x p.2 y) := (bbits hf).comp (by fun_prop)
  have g : Bounded (fun p : I × I => W f p.1 x p.2) := (bbits hf).comp (by fun_prop)
  erw [Measure.volume_eq_prod,integral_prod_symm _ h.int,integral_prod_symm _ (g.mul h).int]
  simp only [W,integral_mul_const,int_in hf (x,_),integral_const,probReal_univ,one_smul]
  unfold C₂ W
  simp only [mul_comm]
  rfl

lemma raw₂₃ (hf : Measurable f) (x y : I) :
    (∫ p : I × I, raw f p.1 p.2 x y) =
    N f x y - charge (flipOuter f) y x - value f := by
  rw [raw_int (c:=fun _ => x) (d:=fun _ => y) hf measurable_fst measurable_snd
    measurable_const measurable_const]
  have h : Bounded (fun p : I × I => W f p.2 x y) := (bbits hf).comp (by fun_prop)
  have g : Bounded (fun p : I × I => W f p.1 p.2 x) := (bbits hf).comp (by fun_prop)
  erw [Measure.volume_eq_prod,integral_prod_symm _ h.int,integral_prod_symm _ (g.mul h).int]
  simp only [W,integral_mul_const,int_in hf (_,x),int_in hf (x,y),
    integral_const,probReal_univ,one_smul]
  unfold charge W
  simp only [mul_comm]
  rfl

lemma Z_eq (hf : Measurable f) (x y : I) :
    Z f x y = (∫ z, W f x z y) - C₂ f x y - C₁ f x y := by
  have h : Bounded (fun z => W f x z y) := (bbits hf).comp (by fun_prop)
  have g : Bounded (fun z => N f x z) := (bn hf).comp (by fun_prop)
  have l : Bounded (fun z => D f z y) := (byOut hf).comp (by fun_prop)
  unfold Z C₁ C₂
  rw [← integral_sub h.int (h.mul g).int,← integral_sub (h.sub (h.mul g)).int (h.mul l).int]
  apply integral_congr_ae
  filter_upwards with z
  ring

end Colouring.Continuum.Hessian
