module

public import TreeNovel

@[expose] public section


/-! A rank of zero ordinary measure is marked. It acts only at
the center. The first-order trial has no adjacent ones involving it. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Tree.Novel
private def mark (g : Event) : Event :=
  {p | p.2.1 = 0 ∨ (p.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p ∈ g)}

private lemma mark_meas {g : Event} (hg : MeasurableSet g) : MeasurableSet (mark g) :=
  (measurableSet_eq_fun measurable_snd.fst measurable_const).union
    ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd.snd measurable_const).compl.inter hg))

private lemma all3 {μ ν ρ : Measure I}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {A B C : I → Prop} (ha : ∀ᵐ x ∂μ, A x) (hb : ∀ᵐ x ∂ν, B x) (hc : ∀ᵐ x ∂ρ, C x) :
    ∀ᵐ x ∂μ.prod (ν.prod ρ), A x.1 ∧ B x.2.1 ∧ C x.2.2 :=
  (measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually ha).and
    (measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually
      ((measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually hb).and
        (measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually hc)))

private lemma all4 {μ ν ρ ξ : Measure I}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    {A B C D : I → Prop} (ha : ∀ᵐ x ∂μ, A x) (hb : ∀ᵐ x ∂ν, B x) (hc : ∀ᵐ x ∂ρ, C x)
    (hd : ∀ᵐ x ∂ξ, D x) :
    ∀ᵐ x ∂μ.prod (ν.prod (ρ.prod ξ)), A x.1 ∧ B x.2.1 ∧ C x.2.2.1 ∧ D x.2.2.2 :=
  (measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually ha).and
    (measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually (all3 hb hc hd))

theorem center_trial {g : Event} (hg : MeasurableSet g) (ho : Best 1 g) :
    1 ≤ 3*M g - 4*J g := by
  let v : Measure I := volume
  let d := Measure.dirac (0:I)
  have hc : ∀ᵐ x ∂d, x = 0 := by simp [d]
  have hu : ∀ᵐ x ∂v, x ≠ 0 := volume.ae_ne _
  have hm : mean (mark g) v v v = M g := by
    apply measureReal_congr (μ := v.prod (v.prod v))
    filter_upwards [all3 hu hu hu] with x hx
    simp [mark,hx.1,hx.2.1,hx.2.2]
  have hj : adjacent (mark g) v v v v = J g := by
    apply measureReal_congr (μ := v.prod (v.prod (v.prod v)))
    filter_upwards [all4 hu hu hu hu] with x hx
    simp [mark,joint,both,left,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have hm' : mean (mark g) v d v = 1 := by
    refine (measureReal_congr (μ := v.prod (d.prod v)) (t := univ) ?_).trans probReal_univ
    filter_upwards [all3 hu hc hu] with x hx
    simp [mark,hx.2.1]
  have null (a b c e : Measure I) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      [IsProbabilityMeasure c] [IsProbabilityMeasure e]
      (hz : ∀ᵐ p ∂a.prod (b.prod (c.prod e)), p ∉ joint (mark g)) :
      adjacent (mark g) a b c e = 0 := by
    refine (measureReal_congr (μ := a.prod (b.prod (c.prod e))) (t := ∅) ?_).trans (by simp)
    filter_upwards [hz] with x hx
    simp [hx]
  have h1 : adjacent (mark g) d v v v = 0 := by
    apply null
    filter_upwards [all4 hc hu hu hu] with x hx
    simp [mark,joint,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have h2 : adjacent (mark g) v d v v = 0 := by
    apply null
    filter_upwards [all4 hu hc hu hu] with x hx
    simp [mark,joint,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have h3 : adjacent (mark g) v v d v = 0 := by
    apply null
    filter_upwards [all4 hu hu hc hu] with x hx
    simp [mark,joint,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have h4 : adjacent (mark g) v v v d = 0 := by
    apply null
    filter_upwards [all4 hu hu hu hc] with x hx
    simp [mark,joint,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have h := new_type ho (mark_meas hg) v 0 hm hj
  dsimp only at h
  have ha : 0 ≤ mean (mark g) d v v := measureReal_nonneg
  have hb : 0 ≤ mean (mark g) v v d := measureReal_nonneg
  dsimp only [d] at *
  linarith

end Colouring.Tree.Novel
#print axioms Colouring.Tree.Novel.center_trial
