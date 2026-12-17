module

public import DeleteSetup
public import TreeCollapse

@[expose] public section


/-! The pair payoff counts every pair in the two windows. The third term
of the collision count is the actual shared low pair. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree PairStep Collapse
variable {f : Rule} {s : I} {τ : ℝ}

def low (s : I) := (block s).indicator (1 : I × I → ℝ)
def first (s : I) (x : T) := low s (x.1,x.2.1)
def last (s : I) (x : T) := low s x.2

lemma bm (s : I) : MeasurableSet (block s) := measurableSet_Iic.prod measurableSet_Iic
lemma bfirst (s : I) : Bounded (first s) :=
  (Bounded.one.indicator (bm s)).comp (measurable_fst.prodMk measurable_snd.fst)
lemma blast (s : I) : Bounded (last s) :=
  (Bounded.one.indicator (bm s)).comp measurable_snd

def mf (s : I) (f : Rule) (x : T) := first s x*bits f x + last s x*bits f x
def jf (s : I) (f : Rule) (z : Tree.Quad) :=
  first s (left z)*coll f z + first s z.2*coll f z + last s z.2*coll f z

lemma bmf (s : I) (hf : Measurable f) : Bounded (mf s f) :=
  ((bfirst s).mul (bbits hf)).add ((blast s).mul (bbits hf))
lemma bjf (s : I) (hf : Measurable f) : Bounded (jf s f) :=
  ((((bfirst s).comp left_meas).mul (bcoll hf)).add
    (((bfirst s).comp measurable_snd).mul (bcoll hf))).add
      (((blast s).comp measurable_snd).mul (bcoll hf))

lemma extract (s : I) {g : T → ℝ} (hg : Bounded g) :
    (∫ x, first s x*g x) = (∫ p in block s, row outward g p) ∧
    (∫ x, last s x*g x) = (∫ p in block s, row inward g p) := by
  constructor
  · rw [← gate_eq outward_mp (bm s) hg.int]
    apply integral_congr_ae
    filter_upwards with x
    change (block s).indicator (1 : I × I → ℝ) (x.1,x.2.1)*g x =
      {y : T | (y.1,y.2.1) ∈ block s}.indicator g x
    by_cases h : (x.1,x.2.1) ∈ block s <;> simp [indicator,h]
  · rw [← gate_eq inward_mp (bm s) hg.int]
    apply integral_congr_ae
    filter_upwards with x
    change (block s).indicator (1 : I × I → ℝ) x.2*g x =
      {y : T | y.2 ∈ block s}.indicator g x
    by_cases h : x.2 ∈ block s <;> simp [indicator,h]

def lcost (f : Rule) (x : T) := bits f x * n f (x.1,x.2.1)
def rcost (f : Rule) (x : T) := bits f x * Y f x.2

lemma blcost (hf : Measurable f) : Bounded (lcost f) :=
  (bbits hf).mul ((bn hf).comp (measurable_fst.prodMk measurable_snd.fst))
lemma brcost (hf : Measurable f) : Bounded (rcost f) :=
  (bbits hf).mul ((byOut hf).comp measurable_snd)

lemma mean_pairs (hf : Measurable f) (s : I) :
    (∫ x, mf s f x) = ∫ p in block s, n f p + Y f p := by
  unfold mf
  rw [integral_add ((bfirst s).mul (bbits hf)).int ((blast s).mul (bbits hf)).int,
    (extract s (bbits hf)).1,(extract s (bbits hf)).2,add_comm]
  exact (integral_add (row_int inward_mp (bbits hf).int).integrableOn
    (row_int outward_mp (bbits hf).int).integrableOn).symm.trans (integral_congr_ae
      (Filter.Eventually.of_forall fun p => congrArg₂ (· + ·) (int_in hf p) (int_out hf p)))

lemma joint_pairs (hf : Measurable f) (s : I) :
    (∫ z, jf s f z) = (∫ p in block s, row outward (rcost f) p) +
      (∫ p in block s, n f p * Y f p) + ∫ p in block s, row inward (lcost f) p := by
  have ha := ((bfirst s).comp left_meas).mul (bcoll hf)
  have hb := ((bfirst s).comp measurable_snd).mul (bcoll hf)
  have hc := ((blast s).comp measurable_snd).mul (bcoll hf)
  have mid (p : I × I) : row outward (lcost f) p = n f p * Y f p := by
    change (∫ z, bits f (p.1,p.2,z)*n f p) = _
    rw [integral_mul_const,int_out hf,mul_comm]
  unfold jf
  rw [integral_add (ha.add hb).int hc.int,integral_add ha.int hb.int,
    outgoing_cost hf (bfirst s),incoming_cost hf (bfirst s),incoming_cost hf (blast s)]
  simp_rw [mul_assoc]
  erw [(extract s (brcost hf)).1,(extract s (blcost hf)).1,(extract s (blcost hf)).2,funext mid]

lemma payoff_int (hf : Measurable f) (τ : ℝ) : Integrable (Removal.payoff f τ) volume :=
  ((((bn hf).int.add (byOut hf).int).const_mul τ).sub ((bn hf).mul (byOut hf)).int |>.sub
    (row_int inward_mp (blcost hf).int)).sub (row_int outward_mp (brcost hf).int)

theorem payoff_sum (hf : Measurable f) (τ : ℝ) (s : I) :
    (∫ p in block s, Removal.payoff f τ p) = τ*(∫ x, mf s f x)-(∫ z, jf s f z) := by
  have hm := (((bn hf).int.add (byOut hf).int).const_mul τ).integrableOn (s := block s)
  have hc := ((bn hf).mul (byOut hf)).int.integrableOn (s := block s)
  have il := (row_int inward_mp (blcost hf).int).integrableOn (s := block s)
  have ir := (row_int outward_mp (brcost hf).int).integrableOn (s := block s)
  change (∫ p in block s, τ*(n f p + Y f p) - n f p * Y f p -
      row inward (lcost f) p - row outward (rcost f) p) = _
  erw [integral_sub ((hm.sub hc).sub il) ir,integral_sub (hm.sub hc) il,
    integral_sub hm hc,integral_const_mul,mean_pairs hf,joint_pairs hf]
  simp only [Pi.add_apply]
  ring

end Colouring.Continuum.Removal
#print axioms Colouring.Continuum.Removal.payoff_sum
