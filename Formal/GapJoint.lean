module

public import GapBase

@[expose] public section


/-! No surplus from the separated pair even when the crossing is at the
left endpoint. With no overflow the two product terms combine exactly. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate Removal
variable {f g : Rule} {e X s m w : I} {k j : ℝ} (a : Endpoint f g e X s m)

include a
lemma crossing_left (c : Crossing f w) (i : I) (hi : i<w) :
    (upperTrace f i:ℝ) ≤ 1-(w:ℝ) := by
  rcases c.lo.eq_or_lt with he|hl
  · rw [← he]
    exact a.active.proj.caps.1 _ (hi.trans_le c.hi)
  exact c.left hl i hi

theorem crossing_joint (c : Crossing f w)
    (hj : j=1 ∨ (j=0 ∧ cubic f (lowerCut (flipOuter f)) w=0)) :
    let z := (w:ℝ)-t f
    (w:ℝ)*penalty f 1+z*cubic f (lowerCut (flipOuter f)) w ≤
      (w:ℝ)*(area f+j*(w:ℝ)*z)*area (flipOuter f)/u f := by
  have h := a.active.sel
  have hp := a.active.proj
  have ht := projection_overflow h hp.positive hp.orient.1 hp.orient.2
  have hz : 0 ≤ (w:ℝ)-t f := sub_nonneg.mpr c.lo
  dsimp only
  rw [le_div_iff₀ (upos h)]
  rcases hj with hj|⟨hj,hc⟩
  · rw [hj,one_mul]
    have cap : ∀ᵐ b, b < w → clipped f b+((w:ℝ)-t f) ≤ u f := by
      filter_upwards [width_trace h.meas h.alt h.min] with b hb
      intro hl
      have hr : clipped f b ≤ (upperTrace f b:ℝ)-q f :=
        (min_le_left _ _).trans_eq (hb (hl.trans_le c.hi))
      unfold u
      linarith only [hr,a.crossing_left c b hl]
    have r := mul_le_mul_of_nonneg_left (joint_raw h c.hi hz cap) w.2.1
    rw [ht] at r
    have v := mul_le_mul_of_nonneg_left (cubic_bound h c.hi) (mul_nonneg (upos h).le hz)
    linarith only [r,v]
  rw [hj,hc]
  have r := mul_le_mul_of_nonneg_left (clipped_product h) w.2.1
  rw [ht] at r
  linarith only [r]

omit a in
lemma crossing_saving (h : Selected f) (c : Crossing f w)
    (hl : 0.288 < (w:ℝ)) (hu : (w:ℝ) < 0.38) :
    let z := (w:ℝ)-t f
    (w:ℝ)^2*z^2-z*(∫ x in Ioc (lowerCut (flipOuter f)) w, surplus f 1 w x) ≤
      ((w:ℝ)^2/2+(1-2*(w:ℝ))^2/128)*z^2 + z^4+L₀ f w := by
  have hz : 0 ≤ (w:ℝ)-t f := sub_nonneg.mpr c.lo
  have hs := surplus_sum h (w:=w) (by linarith) c.lo (by linarith)
  have he : 0 ≤ L₀ f w := Child.highLoss_nonneg h.meas
    (unitInterval.coe_lt_one.mp (by linarith)) (by linarith)
  dsimp only at hs ⊢
  let r := ((w:ℝ)-(1-2*(w:ℝ))/8)*L₀ f w/(1-2*(w:ℝ))
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) he) (by linarith)
  have hr' : r ≤ 4*L₀ f w := by
    unfold r
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (show 0 ≤ 4*(1-2*(w:ℝ))-((w:ℝ)-(1-2*(w:ℝ))/8) by linarith) he]
  change ((w:ℝ)-t f)*(_-Real.sqrt r) ≤ _ at hs
  have hq := sq_nonneg (((w:ℝ)-t f)^2-Real.sqrt r/2)
  rw [sub_sq,div_pow,Real.sq_sqrt hr] at hq
  linarith only [mul_le_mul_of_nonneg_left hs hz,hq,hr']

#print axioms crossing_joint
#print axioms crossing_saving
end Colouring.Continuum.Endpoint
