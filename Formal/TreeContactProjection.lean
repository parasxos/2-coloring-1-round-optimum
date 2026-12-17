module

public import TreeContactFields

@[expose] public section


/-! F08 input. A failure at an actual optimizer produces the scalar
counterexample checked by the closed cover. In particular all
conditional bounds concern a common choice of widths and moments. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring

open Colouring.Tree
namespace Continuum.Onset
variable {f : Rule} {τ k : ℝ}

theorem bad_contact (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hb : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k)
    (hn : ¬ ContactConclusion τ f) :
    Sharp.BadContact (((lowerCut f:ℝ)+(lowerCut (flipOuter f):ℝ))/2)
      ((lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ)) (1-τ)
      (area f) (area (flipOuter f)) (directionCost f τ) gamma
      (commonArea f+area (flipOuter f)) := by
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let d := 1-τ
  let D := q-t
  let w := (q+t)/2
  let s : I := ⟨d,(sub_pos.mpr a.lt).le,sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  have hq : w+D/2 = q := by unfold w D; ring
  have ht : w-D/2 = t := by unfold w D; ring
  have hu : 1-2*w = 1-q-t := by unfold w; ring
  have hτ : 1-d = τ := sub_sub_cancel 1 τ
  have hT : 0 ≤ directionCost f τ := le_trans
    (mul_nonneg (sub_nonneg.mpr a.lt.le) (abs_nonneg _)) (a.directional_bound hk hb)
  change Sharp.BadContact w D d _ _ _ _ _
  constructor
  · obtain ⟨hd,h₁,h₂,h₃,_⟩ := a.certificate
    have h₄ : t ≤ q := a.orient
    change 0.242 < t at h₁
    change q < 0.518 at h₂
    change 12/137 < d at hd
    change w < 0.426 at h₃
    rw [hq,ht]
    exact ⟨by unfold w; linarith only [h₁,h₄],h₃.le,sub_nonneg.mpr h₄,
      by unfold D; linarith only [h₁,h₂],by linarith only [hd],
      by unfold d; linarith only [a.lower],h₁.le,h₂.le⟩
  · obtain ⟨hA,hB,_⟩ := a.penalty_bounds
    exact ⟨hA,hB,hT,add_nonneg a.common_area_bounds.1 hB⟩
  · rw [hq,ht,hτ]
    exact ⟨gamma_bounds.1.le.trans gamma_lower,true_coefficient_bounds.2,a.deletion_ceiling hk hb⟩
  · rw [hq,ht,hu]
    exact a.cover_bottom
  · rw [hτ]
    dsimp only [directionCost,w,D,q,t,d]
    rw [(a.contact.moments a.pos).1]
    ring
  · rw [hu]
    exact a.directional_bound hk hb
  · rw [hq,ht,hu]
    rcases a.contact_envelopes hs a.orient with ⟨_,_,hl,_⟩|⟨_,hr⟩
    · exact le_max_of_le_left hl
    exact le_max_of_le_right hr
  · rw [hq,ht,hu]
    exact a.cover_rate hT
  · rw [hq,ht,hu]
    dsimp only
    intro h₁ h₂ R U hR hr hU hθ
    exact a.absorb hk hb hR hU hr h₁ h₂ hθ
  · rw [hq,ht,hu]
    exact a.cover_margin hk hb hn

end Continuum.Onset

theorem contact_of_cover
    (h : ∀ w D d A B T γ r, ¬ Sharp.BadContact w D d A B T γ r)
    (k : ℝ) (hk : Sharp.BinaryMinimum Continuum.gamma k)
    (hb : completedIidOptimum (volume : Measure I) = Sharp.binary Continuum.gamma k)
    (τ : ℝ) (f : Continuum.Rule) (o : Continuum.Onset τ f) :
    ContactConclusion τ f := by
  by_contra hn
  exact h _ _ _ _ _ _ _ _ (o.bad_contact hk hb hn)

end Colouring
#print axioms Colouring.Continuum.Onset.bad_contact
#print axioms Colouring.contact_of_cover
