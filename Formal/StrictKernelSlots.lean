module

public import StrictKernelFields

@[expose] public section


/-! Relabel the two marked slots as the first pair and integrate the
other two. This avoids assumptions on the kernel along the diagonal. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open Collapse
variable {f : Rule} {g : I → ℝ}
abbrev P := I × I

private lemma middle : MeasurePreserving
    (fun p : Tree.Quad => (p.1,p.2.2.1,p.2.1,p.2.2.2)) volume volume :=
  (MeasurePreserving.id volume).prod centerFirst

private lemma last : MeasurePreserving
    (fun p : Tree.Quad => (p.1,p.2.1,p.2.2.2,p.2.2.1)) volume volume :=
  (MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)

def joint (f : Rule) (g : I → ℝ) (i j : Fin 4) (x : Q) :=
  g (x i)*g (x j)*Tree.field 1 (event f) x

lemma joint_bd (hf : Measurable f) (hg : Bounded g) (i j : Fin 4) : Bounded (joint f g i j) := by
  have he : Bounded (Tree.payoff 1 (event f)) := by
    have e : Tree.payoff 1 (event f) = fun p => raw f p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      funext fun p => (raw_pay f p).symm
    rw [e]; exact raw_bd hf
  exact ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).mul
    (he.comp Tree.order4_pres.measurable)

private lemma position (hf : Measurable f) (hg : Bounded g) {i j : Fin 4}
    {r : P × P → Tree.Quad} (hr : MeasurePreserving r volume volume)
    (u : Tree.Quad → ℝ) (hu : Bounded u)
    (h₁ : ∀ x : Q, u (Tree.order4 x) = g (x i)*g (x j))
    (h₂ : ∀ p : P × P, u (r p) = g p.1.1*g p.1.2) :
    (∫ x, joint f g i j x) = ∫ p : P, g p.1*g p.2 *
      (∫ z, raw f (r (p,z)).1 (r (p,z)).2.1 (r (p,z)).2.2.1 (r (p,z)).2.2.2) := by
  have he : Measurable (fun p => u p * Tree.payoff 1 (event f) p) := (hu.meas.mul (Tree.payoff_meas (event_meas hf) 1))
  have h₀ : (∫ x, joint f g i j x) =
      ∫ p : P × P, u (r p)*Tree.payoff 1 (event f) (r p) := by
    simp only [joint,Tree.field,← h₁]
    exact (integral_map Tree.order4_pres.aemeasurable he.aestronglyMeasurable).symm.trans
      ((by rw [Tree.order4_pres.map_eq,hr.map_eq] :
        (∫ p, u p * Tree.payoff 1 (event f) p ∂volume.map Tree.order4) =
          ∫ p, u p * Tree.payoff 1 (event f) p ∂volume.map r).trans
            (integral_map hr.aemeasurable he.aestronglyMeasurable))
  rw [h₀]
  simp_rw [h₂,← raw_pay]
  have hi := ((hg.comp (measurable_fst (β:=P)).fst).mul
    (hg.comp measurable_fst.snd)).mul ((raw_bd hf).comp hr.measurable)
  erw [Measure.volume_eq_prod,integral_prod _ hi.int]
  simp only [integral_const_mul]

def term (f : Rule) (p : P) := F₂ f p.1 p.2 + m₁ f p.2 - 6*value f

lemma term_bd (hf : Measurable f) : Bounded (term f) :=
  ((F₂_bd hf).add ((m₁_bd hf).comp measurable_snd)).sub (Bounded.const _)

set_option maxHeartbeats 800000 in
lemma terms (hf : Measurable f) (hg : Bounded g) :
    Tree.quadratic 1 (event f) g = ∫ p, g p.1*g p.2 * term f p := by
  have r : MeasurePreserving (fun p : P × P => (p.1.1,p.1.2,p.2.1,p.2.2)) volume volume :=
    volume_preserving_prodAssoc
  have j := fun i k => (joint_bd hf hg i k).int
  have j₁ := (j 0 1).add (j 0 2)
  have j₂ := j₁.add (j 0 3)
  have j₃ := j₂.add (j 1 2)
  have j₄ := j₃.add (j 1 3)
  have e : Tree.quadratic 1 (event f) g = (∫ x, joint f g 0 1 x) + (∫ x, joint f g 0 2 x) +
      (∫ x, joint f g 0 3 x) + (∫ x, joint f g 1 2 x) + (∫ x, joint f g 1 3 x) +
      (∫ x, joint f g 2 3 x) := by
    erw [← integral_add (j 0 1) (j 0 2),← integral_add j₁ (j 0 3),← integral_add j₂ (j 1 2),
      ← integral_add j₃ (j 1 3),← integral_add j₄ (j 2 3)]
    simp only [joint,Tree.quadratic,Tree.twoSlots,add_mul,Pi.add_apply]
  have a : Bounded (fun p : Tree.Quad => g p.1) := hg.comp measurable_fst
  have b : Bounded (fun p : Tree.Quad => g p.2.1) := hg.comp measurable_snd.fst
  have c : Bounded (fun p : Tree.Quad => g p.2.2.1) := hg.comp measurable_snd.snd.fst
  have d : Bounded (fun p : Tree.Quad => g p.2.2.2) := hg.comp measurable_snd.snd.snd
  rw [e,position hf hg r _ (a.mul b) (i:=0) (j:=1) (fun _ => rfl) (fun _ => rfl),
    position hf hg (middle.comp r) _ (a.mul c) (i:=0) (j:=2) (fun _ => rfl) (fun _ => rfl),
    position hf hg (last.comp (middle.comp r)) _ (a.mul d) (i:=0) (j:=3)
      (fun _ => rfl) (fun _ => rfl),
    position hf hg (Tree.rot_pres.comp (last.comp r)) _ (b.mul c) (i:=1) (j:=2)
      (fun _ => rfl) (fun _ => rfl),
    position hf hg (last.comp (Tree.rot_pres.comp (last.comp r))) _ (b.mul d) (i:=1) (j:=3)
      (fun _ => rfl) (fun _ => rfl),
    position hf hg (r.comp Measure.measurePreserving_swap) _ (c.mul d) (i:=2) (j:=3)
      (fun _ => rfl) (fun _ => rfl)]
  have bi {r : P × P → Tree.Quad} (hr : MeasurePreserving r volume volume) :
      Integrable (fun p : P => g p.1*g p.2 *
        ∫ z, raw f (r (p,z)).1 (r (p,z)).2.1 (r (p,z)).2.2.1 (r (p,z)).2.2.2) volume :=
    (((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      (row₂ ((raw_bd hf).comp hr.measurable))).int
  have i₁ := (bi r).add (bi (middle.comp r))
  have i₂ := i₁.add (bi (last.comp (middle.comp r)))
  have i₃ := i₂.add (bi (Tree.rot_pres.comp (last.comp r)))
  have i₄ := i₃.add (bi (last.comp (Tree.rot_pres.comp (last.comp r))))
  erw [← integral_add (bi r) (bi (middle.comp r)),
    ← integral_add i₁ (bi (last.comp (middle.comp r))),
    ← integral_add i₂ (bi (Tree.rot_pres.comp (last.comp r))),
    ← integral_add i₃ (bi (last.comp (Tree.rot_pres.comp (last.comp r)))),
    ← integral_add i₄ (bi (r.comp Measure.measurePreserving_swap))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,Function.comp_apply,Tree.rot,Tree.left,Prod.swap,raw₀₁ hf,raw₀₂ hf,
    raw₀₃ hf,raw₁₂ hf,raw₁₃ hf,raw₂₃ hf,term,F₂,K,m₁,Z_eq hf]
  ring

#print axioms terms
end Colouring.Continuum.Hessian
