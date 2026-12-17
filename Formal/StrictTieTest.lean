module

public import StrictTieKernel

@[expose] public section


/-!
M05. Rectangular tests on an isolated set of ties have vanishing integral.
All four factors vary. The three terms indexed by the tied triple cancel.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f g : Rule} {τ : ℝ} {h : I → ℝ}

theorem tieKernel_int (hf : Measurable f) (τ : ℝ) :
    Integrable (tieKernel τ f) volume := by
  have int {u : T × I → Bool} (hu : Measurable u) :
      Integrable (fun p => bit (u p)) volume :=
    Integrable.of_bound ((measurable_of_finite bit).comp hu).aestronglyMeasurable 1
      (Eventually.of_forall (fun _ => bit_norm _))
  exact ((integrable_const τ).sub (int (meas_prior hf))).sub (int (meas_after hf))

private theorem bit_mean {u : I → Bool} (hu : Measurable u) :
    Integrable (fun l => bit (u l)) volume ∧ (∫ l, bit (u l)) = (mass u:ℝ) := by
  refine ⟨Integrable.of_bound ((measurable_of_finite bit).comp hu).aestronglyMeasurable 1
    (Eventually.of_forall (fun _ => bit_norm _)),?_⟩
  change _ = volume.real {l | u l = true}
  simpa [bit,Set.indicator] using (integral_indicator_one (μ:=volume)
    (show MeasurableSet {l | u l = true} from measurableSet_eq_fun hu measurable_const))

theorem tieKernel_avg (hf : Measurable f) (τ : ℝ) (x : T) :
    (∫ l : I, tieKernel τ f (x,l)) = τ - incident f x := by
  have l := bit_mean (u:=prior f x) ((meas_prior hf).comp (measurable_const.prodMk measurable_id))
  have r := bit_mean (u:=after f x) ((meas_after hf).comp (measurable_const.prodMk measurable_id))
  unfold tieKernel incident
  erw [integral_sub ((integrable_const τ).sub l.1) r.1,integral_sub (integrable_const τ) l.1,
    integral_const,probReal_univ,one_smul,l.2,r.2]
  ring

private theorem outer_zero (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hb : ∀ x, |h x| ≤ 1) (opt : Best τ (event f))
    (eq : τ*M (event g)-J (event g) = τ*M (event f)-J (event f))
    (iso : interaction f g = 0)
    (ht : ∀ x, incident f x ≠ τ → diff f g x = 0) :
    (∫ p : T × I, h p.2 * (tieKernel τ f p * diff f g p.1)) = 0 := by
  have eqn := neutral_variation hf hg opt hh hb eq iso
  have it : Integrable (fun p : T × I => tieKernel τ f p * diff f g p.1) volume :=
    (tieKernel_int hf τ).mul_bdd ((meas_diff hf hg).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => norm_diff f g p.1))
  have mt : Measurable (fun p : T × I => triSum h p.1) := by
    clear hf hg
    unfold triSum
    fun_prop
  have ia : Integrable (fun p : T × I => triSum h p.1 * (tieKernel τ f p * diff f g p.1)) volume := by
    apply it.bdd_mul mt.aestronglyMeasurable (c:=3)
    filter_upwards with p
    rw [Real.norm_eq_abs]
    unfold triSum
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hb p.1.1),abs_le.mp (hb p.1.2.1),abs_le.mp (hb p.1.2.2)]
  have ib : Integrable (fun p : T × I => h p.2 * (tieKernel τ f p * diff f g p.1)) volume :=
    it.bdd_mul (hh.comp measurable_snd).aestronglyMeasurable (c:=1)
      (Eventually.of_forall fun p => by simp only [Real.norm_eq_abs]; exact hb _)
  have z : (∫ p : T × I, triSum h p.1 * (tieKernel τ f p * diff f g p.1)) = 0 := by
    rw [Measure.volume_eq_prod] at ia ⊢
    rw [integral_prod _ ia]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [integral_const_mul,integral_mul_const,tieKernel_avg hf]
    by_cases he : incident f x = τ
    · simp [he]
    · simp [ht x he]
  simp only [sum4,add_mul,integral_add ia ib,z,zero_add] at eqn
  exact eqn

theorem tie_test (hf : Measurable f) (opt : Best τ (event f))
    {U : Set T} (hu : MeasurableSet U) (hi : Isolated U)
    (ht : ∀ x ∈ U, incident f x = τ) {b : Bool} (hb : ∀ x ∈ U, f x = b)
    {A : Set I} (ha : MeasurableSet A) :
    (∫ p in U ×ˢ A, tieKernel τ f p) = 0 := by
  classical
  let g : Rule := fun x => if x ∈ U then !b else f x
  have hg : Measurable g := Measurable.ite hu measurable_const hf
  have iso : interaction f g = 0 := by
    funext x
    by_cases hx : (x 0,x 1,x 2) ∈ U
    · have hy := hi x hx
      simp [interaction,diff,g,hy]
    · simp [interaction,diff,g,hx]
  have van : linear (2-2*τ) f g = 0 := by
    funext x
    by_cases hx : x ∈ U
    · simp only [linear,ht x hx,Pi.zero_apply]; ring
    · simp [linear,diff,g,hx]
  have eq : τ*M (event g)-J (event g) = τ*M (event f)-J (event f) := by
    have e := (variation (2-2*τ) hf hg).2
    simp only [van,iso,Pi.zero_apply,integral_zero,tilt,point,agreement_event hf,agreement_event hg] at e
    unfold M
    change τ*mean g-J (event g) = τ*mean f-J (event f)
    linarith only [e]
  let h := A.indicator (1:I → ℝ)
  have hh : Measurable h := measurable_const.indicator ha
  have ht' : ∀ x, incident f x ≠ τ → diff f g x = 0 := by
    intro x h'
    have nx : x ∉ U := fun e => h' (ht x e)
    simp [diff,g,nx]
  have hm := outer_zero hf hg hh (fun x => by simp [h,indicator]; split <;> norm_num) opt eq iso ht'
  have e : (fun p : T × I => h p.2 * (tieKernel τ f p * diff f g p.1)) =
      fun p => (bit (!b)-bit b)*(U ×ˢ A).indicator (tieKernel τ f) p := by
    funext p
    by_cases hx : p.1 ∈ U
    · by_cases hy : p.2 ∈ A <;> simp [h,hx,hy,diff,g,hb _ hx]; ring
    · simp [h,hx,diff,g]
  rw [e,integral_const_mul,integral_indicator (hu.prod ha)] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by cases b <;> norm_num [bit])

#print axioms tie_test
end Colouring.Continuum
