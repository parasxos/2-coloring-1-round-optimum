module

public import StrictWeak
public import TreeVariation

@[expose] public section


/-!
M05. For a score-neutral change with no consecutive updates the difference
of first variations is a single integral over a triple and an external rank.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def tieKernel (τ : ℝ) (f : Rule) (p : T × I) : ℝ :=
  τ-bit (prior f p.1 p.2)-bit (after f p.1 p.2)
def triSum (h : I → ℝ) (x : T) := h x.1 + h x.2.1 + h x.2.2
def sum4 (h : I → ℝ) (p : T × I) := triSum h p.1 + h p.2
def term4 (h : I → ℝ) (τ : ℝ) (u : T → I → Bool) (f g : Rule) (p : T × I) :=
  sum4 h p * ((τ-bit (u p.1 p.2))*diff f g p.1)

private def left4 (x : Q) : T × I := ((x 0,x 1,x 2),x 3)
private def right4 (x : Q) : T × I := ((x 1,x 2,x 3),x 0)
private theorem split4 (i : Fin 4) :
    MeasurePreserving (fun x : Q =>
      ((x (i.succAbove 0),x (i.succAbove 1),x (i.succAbove 2)),x i)) volume volume :=
  (triple_pres.prod (MeasurePreserving.id volume)).comp
    (Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => I) i))

variable {f g : Rule} {τ : ℝ} {h : I → ℝ}

theorem bit_norm (b : Bool) : ‖bit b‖ ≤ 1 := by cases b <;> norm_num [bit]

theorem term4_int (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hb : ∀ x, |h x| ≤ 1) (τ : ℝ)
    {u : T → I → Bool} (hu : Measurable (fun p : T × I => u p.1 p.2)) :
    Measurable (term4 h τ u f g) ∧ Integrable (term4 h τ u f g) volume := by
  have hm : Measurable (term4 h τ u f g) := by
    have e : Measurable (sum4 h) := by clear hf hg; unfold sum4 triSum; fun_prop
    exact e.mul ((measurable_const.sub ((measurable_of_finite bit).comp hu)).mul
      ((meas_diff hf hg).comp measurable_fst))
  refine ⟨hm,Integrable.of_bound hm.aestronglyMeasurable (4*(‖τ‖+1)) (Eventually.of_forall ?_)⟩
  intro p
  have b : ‖sum4 h p‖ ≤ 4 := by
    rw [Real.norm_eq_abs]
    unfold sum4 triSum
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hb p.1.1),abs_le.mp (hb p.1.2.1),
      abs_le.mp (hb p.1.2.2),abs_le.mp (hb p.2)]
  unfold term4
  rw [norm_mul,norm_mul]
  apply mul_le_mul b _ (by positivity) (by norm_num)
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_diff ..)).trans
    ((norm_sub_le _ _).trans (add_le_add le_rfl (bit_norm _)))

theorem field_bits (τ : ℝ) (f : Rule) (x : Q) :
    field τ (event f) x = τ*bit (f (x 1,x 2,x 3)) -
      bit (f (x 0,x 1,x 2))*bit (f (x 1,x 2,x 3)) -
      (τ*M (event f)-J (event f)) := by
  cases hx : f (x 0,x 1,x 2) <;> cases hy : f (x 1,x 2,x 3) <;>
    simp [field,payoff,order4,event,both,left,bit,indicator,hx,hy]

private theorem weighted_field (hf : Measurable f) (hh : Measurable h) (hb : ∀ x, |h x| ≤ 1)
    (τ : ℝ) : Integrable (fun x => oneSlot h x * field τ (event f) x) volume := by
  apply (field_int (event_meas hf) τ).bdd_mul
    (show Measurable (oneSlot h) by clear hf; unfold oneSlot; fun_prop).aestronglyMeasurable (c := 4)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  unfold oneSlot
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (hb (x 0)),abs_le.mp (hb (x 1)),
    abs_le.mp (hb (x 2)),abs_le.mp (hb (x 3))]

theorem neutral_variation (hf : Measurable f) (hg : Measurable g)
    (opt : Best τ (event f)) (hh : Measurable h) (hb : ∀ x, |h x| ≤ 1)
    (eq : τ*M (event g)-J (event g) = τ*M (event f)-J (event f))
    (iso : interaction f g = 0) :
    (∫ p, sum4 h p * (tieKernel τ f p * diff f g p.1)) = 0 := by
  have best : Best τ (event g) := fun _ hs => (opt _ hs).trans_eq eq.symm
  have e₁ := (opt.variations (event_meas hf) hh hb).1
  have e₂ := (best.variations (event_meas hg) hh hb).1
  obtain ⟨ml,il⟩ := term4_int hf hg hh hb 0 (u:=after f) (meas_after hf)
  obtain ⟨mr,ir⟩ := term4_int hf hg hh hb τ (u:=prior f) (meas_prior hf)
  have pl : MeasurePreserving left4 volume volume := split4 3
  have pr : MeasurePreserving right4 volume volume := split4 0
  have de : (fun p => sum4 h p * (tieKernel τ f p * diff f g p.1)) =
      fun p => term4 h 0 (after f) f g p + term4 h τ (prior f) f g p := by
    funext p
    unfold term4 tieKernel
    ring
  rw [de,integral_add il ir,← pl.map_eq,integral_map pl.aemeasurable ml.aestronglyMeasurable,
    pl.map_eq,← pr.map_eq,integral_map pr.aemeasurable mr.aestronglyMeasurable]
  erw [← integral_add (pl.integrable_comp_of_integrable il) (pr.integrable_comp_of_integrable ir)]
  refine Eq.trans ?_ (show ((∫ x, oneSlot h x * field τ (event g) x) - (∫ x, oneSlot h x * field τ (event f) x)) = 0 by rw [e₂,e₁,sub_zero])
  rw [← integral_sub (weighted_field hg hh hb τ) (weighted_field hf hh hb τ)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,field_bits,field_bits,eq]
  have no := congrFun iso x
  simp only [interaction,Pi.zero_apply] at no
  simp only [term4,left4,right4,oneSlot,sum4,triSum,after,prior]
  have e := congrArg (fun z => (h (x 0)+h (x 1)+h (x 2)+h (x 3))*z) no
  unfold diff at e ⊢
  linarith only [e]
#print axioms neutral_variation
end Colouring.Continuum
