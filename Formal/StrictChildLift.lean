module

public import StrictChildRaw
public import StrictTopDual
public import RemovalScore

@[expose] public section


/-! E05. Realize the actual high child as an inward-pointing rule on
the unit interval. The unrestricted loss is rescaled in dimension four. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child
open Colouring.Tree

variable {f : Rule} {q : I} {k : ℝ}

def high (f : Rule) (hq : q < 1) : Rule := fun p =>
  f (expand hq p.1,expand hq p.2.1,expand hq p.2.2)

def inward (f : Rule) (hq : q < 1) := dualRule (high f hq)
def rank (hq : q < 1) (z : I) := expand hq (σ z)

lemma rank_val (hq : q < 1) (z : I) : (rank hq z:ℝ) = 1-(1-(q:ℝ))*z := by
  change (q:ℝ)+(1-(q:ℝ))*(1-(z:ℝ)) = _
  ring

lemma high_meas (hf : Measurable f) (hq : q < 1) : Measurable (high f hq) :=
  hf.comp ((expand_meas hq).prodMap ((expand_meas hq).prodMap (expand_meas hq)))

lemma high_alt (ha : Alternating f) (hq : q < 1) : Alternating (high f hq) := by
  have h : Monotone (expand hq) := by
    intro x y he
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (x:ℝ) ≤ y from he)
      (sub_nonneg.mpr (show (q:ℝ) ≤ 1 from hq.le)))
  exact fun _ _ _ _ _ _ l m n => ha (h l) (h m) (h n)

lemma inward_alt (ha : Alternating f) (hq : q < 1) : Alternating (inward f hq) :=
  dual_alt (high_alt ha hq)
lemma inward_meas (hf : Measurable f) (hq : q < 1) : Measurable (inward f hq) :=
  dual_meas (high_meas hf hq)

lemma high_moments (hf : Measurable f) (hq : q < 1) :
    let s := 1-(q:ℝ)
    let g := Removal.retained (event f) q
    M g = s^3*mean (high f hq) ∧ J g = s^4*J (event (high f hq)) := by
  have mh := event_meas (high_meas hf hq)
  have he : (affine hq).triple.pull (event (high f hq)) = Removal.retained (event f) q := by
    ext x
    have eq (h : x ∈ Ioc q 1 ×ˢ Ioc q 1 ×ˢ Ioc q 1) :
        (affine hq).triple.e x ∈ event (high f hq) ↔ x ∈ event f := by
      change f (expand hq (Tree.norm q 1 x.1), expand hq (Tree.norm q 1 x.2.1),
        expand hq (Tree.norm q 1 x.2.2)) = true ↔ _
      rw [expand_norm hq h.1,expand_norm hq h.2.1,expand_norm hq h.2.2]
      rfl
    exact ⟨fun h => ⟨(eq h.2).mp h.1,h.2⟩,fun h => ⟨(eq h.2).mpr h.1,h.2⟩⟩
  exact ⟨(congrArg M he.symm).trans ((affine hq).M_pull mh),
    (congrArg J he.symm).trans ((affine hq).J_pull mh)⟩

def highLoss (f : Rule) (q : I) (k : ℝ) :=
  let s := 1-(q:ℝ)
  let g := Removal.retained (event f) q
  8*gamma*k^4 - k*(2*s^3/3-M g) + s^4-2*s*M g+J g

theorem loss_scale (hf : Measurable f) (hq : q < 1) (k : ℝ) :
    highLoss f q k = (1-(q:ℝ))^4*loss (inward f hq) (k/(1-(q:ℝ))) := by
  let s := 1-(q:ℝ)
  have hp : 0 < s := sub_pos.mpr hq
  have ht := high_meas hf hq
  obtain ⟨e,m⟩ := dual_score ht
  rw [agreement_event (dual_meas ht),agreement_event ht,m] at e
  have j : J (event (inward f hq)) = 1-2*mean (high f hq)+J (event (high f hq)) := by
    unfold inward
    linarith only [e]
  obtain ⟨l,r⟩ := high_moments hf hq
  unfold highLoss loss gainAt
  dsimp only
  rw [l,r,j,show M (event (inward f hq)) = 1-mean (high f hq) from m]
  change 0 < 1-(q:ℝ) at hp
  field_simp
  ring

lemma highLoss_nonneg (hf : Measurable f) (hq : q < 1) (hk : 0 < k) :
    0 ≤ highLoss f q k := by
  rw [loss_scale hf hq]
  exact mul_nonneg (by positivity)
    (loss_nonneg (inward_meas hf hq) (div_pos hk (sub_pos.mpr hq)))

#print axioms loss_scale
end Colouring.Continuum.Child
