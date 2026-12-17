module

public import StrictResponse

@[expose] public section

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def Optimal (t : ℝ) (f : Rule) : Prop :=
  ∀ g, Measurable g → tilt t (point f) ≤ tilt t (point g)

def FixedMean (t : ℝ) (f : Rule) : Prop :=
  ∀ g, Measurable g → tilt t (point g) = tilt t (point f) → mean f = mean g

def Isolated (s : Set T) : Prop :=
  ∀ x : Q, (x 0,x 1,x 2) ∈ s → (x 1,x 2,x 3) ∉ s

/-- Rational cuts localize arbitrary measurable tests to sets that
cannot occur at two consecutive windows. -/
theorem isolate_ae {p : T → Prop}
    (h : ∀ s : Set T, MeasurableSet s → Isolated s → ∀ᵐ x, x ∈ s → p x) : ∀ᵐ x, p x := by
  have lr (q : ℚ) : ∀ᵐ x : T, ((x.1:ℝ) < q ∧ (q:ℝ) < x.2.1) → p x := by
    apply h {x : T | (x.1:ℝ) < q ∧ (q:ℝ) < x.2.1}
    · exact (measurableSet_lt (show Measurable (fun x : T => (x.1:ℝ)) by fun_prop)
        (measurable_const (a:=(q:ℝ)))).inter
        (measurableSet_lt (measurable_const (a:=(q:ℝ)))
          (show Measurable (fun x : T => (x.2.1:ℝ)) by fun_prop))
    · intro x hl hr; exact lt_asymm hl.2 hr.1
  have rl (q : ℚ) : ∀ᵐ x : T, ((x.2.1:ℝ) < q ∧ (q:ℝ) < x.1) → p x := by
    apply h {x : T | (x.2.1:ℝ) < q ∧ (q:ℝ) < x.1}
    · exact (measurableSet_lt (show Measurable (fun x : T => (x.2.1:ℝ)) by fun_prop)
        (measurable_const (a:=(q:ℝ)))).inter
        (measurableSet_lt (measurable_const (a:=(q:ℝ)))
          (show Measurable (fun x : T => (x.1:ℝ)) by fun_prop))
    · intro x hl hr; exact lt_asymm hl.1 hr.2
  filter_upwards [distinct_first_pair,ae_all_iff.mpr lr,ae_all_iff.mpr rl] with x hx a b
  rcases lt_or_gt_of_ne hx with lt|gt
  · obtain ⟨q,hq⟩ := exists_rat_btwn (show (x.1:ℝ) < x.2.1 from lt)
    exact a q hq
  · obtain ⟨q,hq⟩ := exists_rat_btwn (show (x.2.1:ℝ) < x.1 from gt)
    exact b q hq

variable {f : Rule} {t : ℝ}
private def adv (t : ℝ) (f : Rule) (b : Bool) (x : T) : ℝ :=
  if b then 1-t/2-incident f x else incident f x-(1-t/2)

private theorem local_best (hf : Measurable f) (h : Optimal t f) (b : Bool) :
    ∀ᵐ x : T, f x ≠ b → 0 ≤ adv t f b x →
      adv t f b x = 0 ∧ ¬ FixedMean t f := by
  classical
  apply isolate_ae
  intro s hs hi
  let U := s ∩ {x | f x ≠ b} ∩ {x | 0 ≤ adv t f b x}
  have hm : Measurable (adv t f b) := by
    cases b
    · exact (meas_incident hf).sub measurable_const
    · exact measurable_const.sub (meas_incident hf)
  have hu : MeasurableSet U := (hs.inter (measurableSet_eq_fun hf
    (measurable_const (a:=b))).compl).inter (measurableSet_le measurable_const hm)
  let g : Rule := fun x => if x ∈ U then b else f x
  have hg : Measurable g := Measurable.ite hu measurable_const hf
  have no : interaction f g = 0 := by
    funext x
    by_cases hx : (x 0,x 1,x 2) ∈ U
    · have hy : (x 1,x 2,x 3) ∉ U := fun e => hi x hx.1.1 e.1.1
      simp [interaction,diff,g,hy]
    · simp [interaction,diff,g,hx]
  have atU (x : T) (hx : x ∈ U) :
      linear t f g x = adv t f b x ∧ diff f g x = (if b then 1 else -1) := by
    have ne : f x ≠ b := hx.1.2
    cases b <;> cases he : f x <;> simp_all only [ne_eq,not_true_eq_false] <;>
      simp [linear,adv,diff,g,hx,he,bit]
  have hp : 0 ≤ linear t f g := by
    intro x
    by_cases hx : x ∈ U
    · exact (show 0 ≤ adv t f b x from hx.2).trans_eq (atU x hx).1.symm
    · simp [linear,diff,g,hx]
  obtain ⟨hint,eq⟩ := variation t hf hg
  simp only [no,Pi.zero_apply,integral_zero,sub_zero] at eq
  have nn := integral_nonneg hp (μ:=volume)
  have opt := h g hg
  have same : tilt t (point g) = tilt t (point f) := by linarith
  have hz : linear t f g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hp hint).mp (by linarith)
  have thin : ∀ᵐ x : T, FixedMean t f → x ∉ U := by
    by_cases fix : FixedMean t f
    · have zero : (∫ x, diff f g x) = 0 := by rw [mean_change hf hg,fix g hg same,sub_self]
      have id : diff f g = fun x => (if b then (1:ℝ) else -1)*U.indicator (1:T → ℝ) x := by
        funext x
        by_cases hx : x ∈ U
        · rw [(atU x hx).2]; simp [hx]
        · simp [diff,g,hx]
      rw [id,integral_const_mul,integral_indicator_one hu] at zero
      have nul : volume.real U = 0 := (mul_eq_zero.mp zero).resolve_left (by split <;> norm_num)
      have ae : ∀ᵐ x : T, x ∉ U := by
        rw [ae_iff]; simpa using ((measureReal_eq_zero_iff (measure_ne_top volume U)).mp nul)
      exact ae.mono fun _ he _ => he
    · exact Filter.Eventually.of_forall fun _ h' => (fix h').elim
  filter_upwards [thin,hz] with x ht hx
  intro xs ne hp
  have xu : x ∈ U := ⟨⟨xs,ne⟩,hp⟩
  exact ⟨(atU x xu).1.symm.trans hx,fun fixed => ht fixed xu⟩

theorem weak_response (hf : Measurable f) (h : Optimal t f) :
    ∀ᵐ x : T, (f x = true → incident f x ≤ 1-t/2) ∧
      (f x = false → 1-t/2 ≤ incident f x) := by
  filter_upwards [local_best hf h true,local_best hf h false] with x h₁ h₀
  constructor
  · intro hx
    by_contra! h'
    have hp : 0 < adv t f false x := sub_pos.mpr h'
    exact hp.ne' (h₀ (by simp [hx]) hp.le).1
  · intro hx
    by_contra! h'
    have hp : 0 < adv t f true x := sub_pos.mpr h'
    exact hp.ne' (h₁ (by simp [hx]) hp.le).1

theorem no_ties (hf : Measurable f) (h : Optimal t f) (fix : FixedMean t f) :
    ∀ᵐ x : T, incident f x ≠ 1-t/2 := by
  filter_upwards [local_best hf h true,local_best hf h false] with x h₁ h₀
  intro eq
  cases hx : f x
  · exact (h₁ (by simp [hx]) (by simp [adv,eq])).2 fix
  · exact (h₀ (by simp [hx]) (by simp [adv,eq])).2 fix

#print axioms weak_response
#print axioms no_ties
end Colouring.Continuum
