module

public import StrictVariation

@[expose] public section


/-!
M03. Localize a trial to a rational separator of ranks one and two.
Consecutive windows cannot both satisfy the same ordered separation.
Countably many gates cover the triple law outside a null diagonal.
-/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def Minimal (t : ℝ) (f : Rule) : Prop :=
  (∀ g, admissible g → tilt t (point f) ≤ tilt t (point g)) ∧
  (∀ g, admissible g → tilt t (point g) = tilt t (point f) → mean f ≤ mean g)

variable {f : Rule} {t : ℝ}
private def trial (t : ℝ) (f : Rule) (s : Set T) [DecidablePred (· ∈ s)] : Rule :=
  fun x => if x ∈ s then (if incident f x < 1-t/2 then true else false) else f x

private theorem local_response (hf : Measurable f) (h : Minimal t f) {s : Set T}
    (hs : MeasurableSet s) (gate : ∀ x : Q, (x 0,x 1,x 2) ∈ s → (x 1,x 2,x 3) ∉ s) :
    ∀ᵐ x ∂volume, x ∈ s → (f x = true ↔ incident f x < 1-t/2) := by
  classical
  let g := trial t f s
  have hg : Measurable g := Measurable.ite hs
    (Measurable.ite (measurableSet_lt (meas_incident hf) measurable_const)
      measurable_const measurable_const) hf
  have h₀ : interaction f g = 0 := by
    funext x
    by_cases hx : (x 0,x 1,x 2) ∈ s
    · simp [interaction,diff,g,trial,gate x hx]
    · simp [interaction,diff,g,trial,hx]
  have hl : 0 ≤ linear t f g := by
    intro x
    by_cases hx : x ∈ s
    · by_cases hi : incident f x < 1-t/2 <;> cases he : f x <;>
        simp [linear,diff,bit,g,trial,hx,he,hi] <;> linarith
    · simp [linear,diff,g,trial,hx]
  obtain ⟨int,eq⟩ := variation t hf hg
  simp only [h₀,Pi.zero_apply,integral_zero,sub_zero] at eq
  have opt := h.1 g hg.nullMeasurable
  have nn := integral_nonneg hl (μ := volume)
  have hz : linear t f g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hl int).mp (by linarith)
  have min := h.2 g hg.nullMeasurable (by linarith)
  have hd : 0 ≤ᵐ[volume] -diff f g := by
    filter_upwards [hz] with x hx
    by_cases hs' : x ∈ s
    · by_cases hi : incident f x < 1-t/2 <;> cases he : f x <;>
        simp [linear,diff,bit,g,trial,hs',he,hi] at hx ⊢ <;> linarith
    · simp [diff,g,trial,hs']
  have dz : -diff f g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae hd (delta_integrable hf hg).neg).mp ?_
    have hp := integral_nonneg_of_ae hd
    refine le_antisymm ?_ hp
    simp only [Pi.neg_apply, integral_neg,mean_change hf hg]
    linarith
  filter_upwards [dz] with x hx
  intro hs'
  by_cases hi : incident f x < 1-t/2 <;> cases he : f x <;>
    simp [diff,bit,g,trial,hs',he,hi] at hx ⊢

theorem distinct_first_pair : ∀ᵐ x : T, x.1 ≠ x.2.1 := by
  have hm : MeasurableSet {x : T | x.1 ≠ x.2.1} :=
    (measurableSet_eq_fun measurable_fst measurable_snd.fst).compl
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall ?_)
  intro x
  exact measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually
    ((volume.ae_ne x).mono fun _ he => ne_comm.mp he)

/-- At the least-mean optimizer, every one has strict positive margin
and every zero has nonpositive margin, almost everywhere. -/
theorem strict_response (hf : Measurable f) (h : Minimal t f) :
    ∀ᵐ x : T, f x = true ↔ incident f x < 1-t/2 := by
  have lr (q : ℚ) : ∀ᵐ x : T, ((x.1:ℝ) < q ∧ (q:ℝ) < x.2.1) →
      (f x = true ↔ incident f x < 1-t/2) := by
    apply local_response hf h (s:={x : T | (x.1:ℝ) < q ∧ (q:ℝ) < x.2.1})
    · exact (measurableSet_lt (show Measurable (fun x : T => (x.1:ℝ)) by fun_prop)
        (measurable_const (a:=(q:ℝ)))).inter
        (measurableSet_lt (measurable_const (a:=(q:ℝ)))
          (show Measurable (fun x : T => (x.2.1:ℝ)) by fun_prop))
    · intro x hl hr; exact lt_asymm hl.2 hr.1
  have rl (q : ℚ) : ∀ᵐ x : T, ((x.2.1:ℝ) < q ∧ (q:ℝ) < x.1) →
      (f x = true ↔ incident f x < 1-t/2) := by
    apply local_response hf h (s:={x : T | (x.2.1:ℝ) < q ∧ (q:ℝ) < x.1})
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

theorem selected_response (t : ℝ) :
    ∃ f : Rule, Measurable f ∧ Alternating f ∧ Minimal t f ∧
      ∀ᵐ x : T, f x = true ↔ incident f x < 1-t/2 := by
  obtain ⟨f,hf,ha,h₁,h₂⟩ := selection t
  exact ⟨f,hf,ha,⟨h₁,h₂⟩,strict_response hf ⟨h₁,h₂⟩⟩

#print axioms variation
#print axioms strict_response
#print axioms selected_response
end Colouring.Continuum
