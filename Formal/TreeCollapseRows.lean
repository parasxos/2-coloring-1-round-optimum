module

public import TreeCollapseSlots

@[expose] public section


/-! F03. Separate the adjacent ordered pairs and the surviving
nonadjacent contribution. The latter uses the changed middle law
and the original two collision prices. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

def mixed (g : I → ℝ) (p : T) := g p.1*g p.2.2*W g p.2.1
def adj (g : I → ℝ) (p : T) := g p.1*g p.2.1 + mixed g p
def price₁ (τ : ℝ) (f : Rule) (p : T) := τ-n f (p.1,p.2.1)
def price₂ (τ : ℝ) (f : Rule) (p : T) := τ-incident f p
def cost₁ (τ : ℝ) (f : Rule) (p : T) := bits f p * price₁ τ f p
def cost₂ (τ : ℝ) (f : Rule) (p : T) := bits f p * price₂ τ f p
def edge (τ : ℝ) (f : Rule) (p : I × I) :=
  τ*(n f p + Y f p) - n f p*Y f p -
    (∫ z, bits f (z,p) * n f (z,p.1)) -
    (∫ w, bits f (p.1,p.2,w) * Y f (p.2,w))

variable {g : I → ℝ} {f : Rule} {τ : ℝ}

lemma bmixed (hg : Bounded g) : Bounded (mixed g) :=
  ((hg.comp measurable_fst).mul (hg.comp measurable_snd.snd)).mul
    ((bW hg).comp measurable_snd.fst)

lemma badj (hg : Bounded g) : Bounded (adj g) :=
  ((hg.comp measurable_fst).mul (hg.comp measurable_snd.fst)).add (bmixed hg)

lemma bcost₁ (hf : Measurable f) (τ : ℝ) : Bounded (cost₁ τ f) :=
  (bbits hf).mul ((Bounded.const τ).sub ((bn hf).comp
    (measurable_fst.prodMk measurable_snd.fst)))

lemma bcost₂ (hf : Measurable f) (τ : ℝ) : Bounded (cost₂ τ f) :=
  (bbits hf).mul ((Bounded.const τ).sub (((bn hf).comp
    (measurable_fst.prodMk measurable_snd.fst)).add ((byOut hf).comp measurable_snd)))

lemma collision_rows (hf : Measurable f) (hg : Bounded g)
    (h : ∀ᵐ p : Tree.Quad, g p.1*g p.2.2.2*coll f p = 0) :
    (∫ p, rem₄ g p * coll f p) =
      (∫ x, rem₃ g x * bits f x * n f (x.1,x.2.1)) +
      (∫ x, adj g x * bits f x * Y f x.2) := by
  rw [← incoming_cost hf (brem₃ hg),← outgoing_cost hf (badj hg),
    ← integral_add (((brem₃ hg).comp measurable_snd).mul (bcoll hf)).int
      (((badj hg).comp left_meas).mul (bcoll hf)).int]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  have he := congrArg (fun u => u*(W g p.2.1*W g p.2.2.1)) hp
  unfold rem₄ rem₃ linear₄ linear₃ density power₄ adj mixed left W
  simp only [W] at he
  linarith only [he]

lemma separate_rows (hf : Measurable f) (ho : Best τ (event f)) (hg : Bounded g)
    (hz : (∫ x, g x) = 0)
    (h : ∀ᵐ p : Tree.Quad, g p.1*g p.2.2.2*coll f p = 0) :
    (∫ p, power₄ (W g) p*payoff τ (event f) p) =
      (∫ x : T, g x.1*g x.2.1 * cost₂ τ f x) +
      (∫ x : T, g x.2.1*g x.2.2 * cost₁ τ f x) +
      (∫ x : T, mixed g x * cost₂ τ f x) := by
  have it := (Bounded.const τ).mul ((brem₃ hg).mul (bbits hf))
  have in' := ((brem₃ hg).mul (bbits hf)).mul
    ((bn hf).comp (measurable_fst.prodMk measurable_snd.fst))
  have id' := ((badj hg).mul (bbits hf)).mul ((byOut hf).comp measurable_snd)
  have ia := ((hg.comp measurable_fst).mul (hg.comp measurable_snd.fst)).mul (bcost₂ hf τ)
  have ib := ((hg.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd)).mul (bcost₁ hf τ)
  have ic := (bmixed hg).mul (bcost₂ hf τ)
  rw [remove_first hf ho hg hz,collision_rows hf hg h,← integral_const_mul,
    ← integral_add in'.int id'.int,← integral_sub it.int (in'.add id').int,
    ← integral_add ia.int ib.int,← integral_add (ia.add ib).int ic.int]
  apply integral_congr_ae
  filter_upwards with x
  rw [cost₁,cost₂,price₁,price₂,show incident f x = n f (x.1,x.2.1) + Y f x.2 from rfl]
  unfold rem₃ density linear₃ adj mixed W
  ring

open PairStep

lemma bweighted {e : (PairStep.P × I) ≃ᵐ T} {F : T → ℝ} (hf : Bounded F) :
    Bounded (row e F) := (hf.comp e.measurable).row

lemma at_pair (hf : Measurable f) (p : PairStep.P) (τ : ℝ) :
    row outward (cost₂ τ f) p + row inward (cost₁ τ f) p = edge τ f p := by
  let G := fun z : I => bits f (z,p)
  let F := fun w : I => bits f (p.1,p.2,w)
  have hg : Bounded G := (bbits hf).comp (measurable_id.prodMk measurable_const)
  have hh : Bounded F := (bbits hf).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hg' := (bn hf).comp (measurable_id.prodMk (measurable_const (a:=p.1)))
  have hh' := (byOut hf).comp ((measurable_const (a:=p.2)).prodMk measurable_id)
  have he : row outward (cost₂ τ f) p =
      (τ-n f p)*Y f p - ∫ w, F w * Y f (p.2,w) := by
    erw [← int_out hf,← integral_const_mul,
      ← integral_sub (hh.int.const_mul _) (hh.mul hh').int]
    apply integral_congr_ae
    filter_upwards with w
    change F w*(τ-(n f p+Y f (p.2,w))) = (τ-n f p)*F w - F w*Y f (p.2,w)
    ring
  have he' : row inward (cost₁ τ f) p =
      τ*n f p - ∫ z, G z * n f (z,p.1) := by
    erw [← int_in hf,← integral_const_mul,
      ← integral_sub (hg.int.const_mul _) (hg.mul hg').int]
    apply integral_congr_ae
    filter_upwards with z
    change G z*(τ-n f (z,p.1)) = τ*G z - G z*n f (z,p.1)
    ring
  rw [he,he',edge]
  unfold F G
  ring

lemma bedge (hf : Measurable f) (τ : ℝ) : Bounded (edge τ f) := by
  rw [← funext (fun p => at_pair hf p τ)]
  exact (bweighted (bcost₂ hf τ)).add (bweighted (bcost₁ hf τ))

lemma row_weight {e : (PairStep.P × I) ≃ᵐ T} (he : MeasurePreserving e volume volume)
    {F : T → ℝ} {a : PairStep.P → ℝ} (hf : Bounded F) (ha : Bounded a) :
    (∫ x, a (e.symm x).1 * F x) = ∫ p, a p * row e F p := by
  let b := fun x => a (e.symm x).1*F x
  have hb : Bounded b := (ha.comp e.symm.measurable.fst).mul hf
  erw [← he.integral_comp' b,Measure.volume_eq_prod,integral_prod _ (he.integrable_comp_of_integrable hb.int)]
  apply integral_congr_ae
  filter_upwards with p
  unfold row
  rw [← integral_const_mul]
  simp [b]

theorem expansion (hf : Measurable f) (ho : Best τ (event f)) (hg : Bounded g)
    (hz : (∫ x, g x) = 0)
    (h : ∀ᵐ p : Tree.Quad, g p.1*g p.2.2.2*coll f p = 0) :
    (∫ p, power₄ (W g) p*payoff τ (event f) p) =
      (∫ p : PairStep.P, g p.1*g p.2 * edge τ f p) +
      (∫ x : T, mixed g x * cost₂ τ f x) := by
  let a := fun p : PairStep.P => g p.1*g p.2
  have ha : Bounded a := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hl := row_weight outward_mp (bcost₂ hf τ) ha
  have hr := row_weight inward_mp (bcost₁ hf τ) ha
  rw [separate_rows hf ho hg hz h]
  congr 1
  apply Eq.trans (congrArg₂ (·+·) hl hr)
  rw [← integral_add (ha.mul (bweighted (bcost₂ hf τ))).int
    (ha.mul (bweighted (bcost₁ hf τ))).int]
  apply integral_congr_ae
  filter_upwards with p
  rw [← mul_add,at_pair hf]

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.expansion
