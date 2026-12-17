module

public import StrictNullBudget
public import StrictPlateau

@[expose] public section


/-!
P02. Convert the refined reverse tail estimate to the same budget
as a null upper plateau. Only the two clipped widths, the cut gap
and the signed estimate with a positive tail height are used.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau
variable {f : Rule} {k : ℝ}

private lemma reverse_small {t q u A T O W : ℝ}
    (ht : 0 < t) (hd : t < q) (hd' : q-t ≤ 0.052*t) (hu : 0.254 < u)
    (hu' : u = 1-q-t) (hT : 0 ≤ T) (hT' : T ≤ 0.048*t*u)
    (ha : A-O ≤ 0.048*q*u) (ho : O*u^2 ≤ (A-O)*T)
    (hw : W = A-(q-t)*(u-T/t)) :
    0 < u-T/t ∧ O ≤ 0.078*T ∧ W ≤ 0.3*t*(u-T/t) := by
  have ht' : t ≤ 0.373 := by linarith
  have hq : q ≤ 0.383 := by linarith
  have hum : 0 < u := by linarith
  have hv : T/t ≤ 0.048*u := (div_le_iff₀ ht).mpr (by linarith only [hT'])
  have hp : 0 < u-T/t := by linarith
  have h₀ : A-O ≤ 0.078*u^2 := by
    linarith only [ha,mul_nonneg (show 0 ≤ 0.078*u-0.048*q by linarith) hum.le]
  have h₁ : O ≤ 0.078*T := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hum)
    linarith only [ho,mul_le_mul_of_nonneg_right h₀ hT]
  refine ⟨hp,h₁,?_⟩
  linarith only [hw,ha,h₁,hT',mul_nonneg (sub_nonneg.mpr hd.le) hp.le,
    mul_le_mul_of_nonneg_left hv ht.le,mul_le_mul_of_nonneg_right hd' hum.le,
    mul_pos ht hum]

theorem reverse_budget (h : Selected f) (hk : Sharp.BinaryMinimum gamma k)
    (hd : t f < q f) (hd' : q f-t f ≤ 0.052*t f)
    (ha : area f-overflow f ≤ 0.048*q f*u f) (ht : T₀ f ≤ 0.048*t f*u f)
    {l : ℝ} (hl : 0 < l) (hh : H f ≤ l*(W₀ f-l*(u f-T₀ f/t f))) : Budget f k := by
  have hp := tpos h
  have hT : 0 ≤ T₀ f := (clipped_nonneg h).2
  obtain ⟨hr,ho,hW⟩ := reverse_small hp hd hd' h.cuts.2.2.1 rfl hT ht ha (clipped_overflow h)
    (show W₀ f = area f-(q f-t f)*(u f-T₀ f/t f) from rfl)
  have hw : 0 ≤ W₀ f := by
    have hm := nonneg_of_mul_nonneg_right ((qt h).2.2.2.2.2.trans hh) hl
    linarith only [hm,mul_pos hl hr]
  have h₁ : H f ≤ (W₀ f)^2/(4*(u f-T₀ f/t f)) := by
    apply hh.trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (W₀ f-2*l*(u f-T₀ f/t f))]
  refine ⟨h,hk,hd,hw,?_,h₁⟩
  have h₂ : H f ≤ 0.075*t f*W₀ f := by
    apply h₁.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hW hw]
  have h₃ : T₀ f/u f ≤ 0.048*t f := (div_le_iff₀ (upos h)).mpr ht
  have h₄ : area f-overflow f-u f*(q f-t f) =
      W₀ f-(overflow f+(q f-t f)*(T₀ f/t f)) := by unfold W₀; ring
  have h₅ := raw_lower h hk
  rw [h₄] at h₅
  have h₆ := mul_nonneg (div_nonneg hT (upos h).le)
    (add_nonneg (overflow_pos f) (mul_nonneg (sub_nonneg.mpr hd.le) (div_nonneg hT hp.le)))
  have he : t f*((q f-t f)*(T₀ f/t f)) = (q f-t f)*T₀ f := by
    rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']
  linarith only [h₅,h₂,h₆,he,mul_le_mul_of_nonneg_right h₃ hw,
    mul_le_mul_of_nonneg_left ho hp.le,mul_le_mul_of_nonneg_right hd' hT,mul_nonneg hp.le hw]

#print axioms reverse_budget
end Colouring.Continuum.Intermediate
