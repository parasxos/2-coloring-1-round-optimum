module

public import EndsIntegral

@[expose] public section


/-! P14. Give each of the four possible free ranks a quarter of
the term where all ranks are marked. This computes the entire
remainder of order at least three with one integral. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Ends
open Collapse Hessian
variable {f : Rule} {s m : I}

def pack (s : I) (p : Tree.Quad) :=
  (1-1/4*mark s p.1)* (mark s p.2.1 * (mark s p.2.2.1 * mark s p.2.2.2))
lemma pack_bd (s : I) : Bounded (pack s) := by
  have w := mark_bd s
  exact ((Bounded.const _).sub ((Bounded.const _).mul (w.comp measurable_fst))).mul
    ((w.comp measurable_snd.fst).mul ((w.comp measurable_snd.snd.fst).mul
      (w.comp measurable_snd.snd.snd)))

def move₁ (p : Tree.Quad) : Tree.Quad := (p.2.1,p.1,p.2.2)
def move₂ (p : Tree.Quad) : Tree.Quad := (p.2.1,p.2.2.1,p.1,p.2.2.2)
def move₃ (p : Tree.Quad) : Tree.Quad := (p.2.1,p.2.2.1,p.2.2.2,p.1)
def undo₂ (p : Tree.Quad) : Tree.Quad := (p.2.2.1,p.1,p.2.1,p.2.2.2)
def undo₃ (p : Tree.Quad) : Tree.Quad := (p.2.2.2,p.1,p.2.1,p.2.2.1)

theorem mp₁ : MeasurePreserving move₁ volume volume :=
  volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id volume)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      volume_preserving_prodAssoc))

lemma swapT : MeasurePreserving (fun p:T => (p.2.1,p.1,p.2.2)) volume volume :=
  volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id volume)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      volume_preserving_prodAssoc))

theorem mp₂ : MeasurePreserving move₂ volume volume :=
  ((MeasurePreserving.id volume).prod swapT).comp mp₁

theorem mp₃ : MeasurePreserving move₃ volume volume :=
  ((MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)).comp mp₂

lemma back₂ : MeasurePreserving undo₂ volume volume :=
  mp₁.comp ((MeasurePreserving.id volume).prod swapT)

lemma back₃ : MeasurePreserving undo₃ volume volume :=
  back₂.comp ((MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap))

def joint (s : I) (f : Rule) (r : Tree.Quad → Tree.Quad) (x : Q) :=
  pack s (r (Tree.order4 x)) * Tree.field 1 (event f) x

lemma joint_int (s : I) (hf : Measurable f) {r : Tree.Quad → Tree.Quad} (hr : Measurable r) :
    Integrable (joint s f r) volume :=
  (((pack_bd s).comp (hr.comp Tree.order4_pres.measurable)).mul
    ((pay_bd hf).comp Tree.order4_pres.measurable)).int

lemma relocate (s : I) (hf : Measurable f) {r u : Tree.Quad → Tree.Quad}
    (hr : Measurable r) (hu : MeasurePreserving u volume volume) (he : ∀ p, r (u p) = p) :
    (∫ x, joint s f r x) = ∫ p, pack s p * pay f (u p) := by
  have hm := (((pack_bd s).comp hr).mul (pay_bd hf)).meas
  have h₁ := integral_map Tree.order4_pres.aemeasurable hm.aestronglyMeasurable
  have h₂ := integral_map hu.aemeasurable hm.aestronglyMeasurable
  rw [Tree.order4_pres.map_eq] at h₁
  rw [hu.map_eq] at h₂
  simp only [he] at h₂
  exact h₁.symm.trans h₂

lemma regroup (s : I) (hf : Measurable f) :
    (∫ x, joint s f id x + joint s f move₁ x + joint s f undo₂ x + joint s f undo₃ x) =
    ∫ p:Tree.Quad, pack s p*inserts f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have i₀ := joint_int s hf (r:=id) measurable_id
  have i₁ := joint_int s hf mp₁.measurable
  have i₂ := joint_int s hf back₂.measurable
  have i₃ := joint_int s hf back₃.measurable
  erw [integral_add ((i₀.add i₁).add i₂) i₃]
  erw [integral_add (i₀.add i₁) i₂,integral_add i₀ i₁,
    relocate s hf (r:=id) measurable_id (MeasurePreserving.id volume) (fun _ => rfl),
    relocate s hf mp₁.measurable mp₁ (fun _ => rfl),
    relocate s hf back₂.measurable mp₂ (fun _ => rfl),
    relocate s hf back₃.measurable mp₃ (fun _ => rfl)]
  have hi {r : Tree.Quad → Tree.Quad} (hr : Measurable r) :=
    ((pack_bd s).mul ((pay_bd hf).comp hr)).int
  have a := hi (r:=id) measurable_id
  have b := hi mp₁.measurable
  have c := hi mp₂.measurable
  have d := hi mp₃.measurable
  erw [← integral_add a b,← integral_add (a.add b) c,← integral_add ((a.add b).add c) d]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,move₁,move₂,move₃,inserts,id_eq,mul_add]

namespace Pins
variable (h : Pins f s m)
include h

theorem remainder :
    (∫ x, joint s f id x + joint s f move₁ x + joint s f undo₂ x + joint s f undo₃ x) =
    (-4*(s:ℝ)^3+2*(s:ℝ)^4)*(j f+H f) := by
  have hi := ((pack_bd s).mul (inserts_bd h.sel.meas)).int
  rw [regroup s h.sel.meas,Measure.volume_eq_prod,integral_prod _ hi]
  have he : (∫ x, ∫ p:T, pack s (x,p)*inserts f x p.1 p.2.1 p.2.2) =
      ∫ x, (1-1/4*mark s x)*((s:ℝ)^3*(12-32*value f)) := by
    apply integral_congr_ae
    filter_upwards [h.triple_int] with x hx
    rw [← hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp only [pack,mul_assoc]
  erw [he,integral_mul_const,integral_sub (integrable_const _) ((mark_bd s).int.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,mark_int]
  have hv : 8*value f = 3+(j f+H f) := by
    unfold value j H
    rw [agreement_event h.sel.meas]
    change 8*(mean f - _) = _
    ring
  rw [show 12-32*value f = -4*(j f+H f) by linarith only [hv]]
  ring

#print axioms remainder
end Pins
end Colouring.Continuum.Ends
