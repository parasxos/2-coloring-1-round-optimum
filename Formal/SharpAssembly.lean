module

public import SharpLocalization
public import SharpDelete
public import SharpEqual
public import TreeBinary

@[expose] public section


/-!
Join C07, C08, C09, C14a, B01, Z09 and E03 at the actual unrestricted
coefficient and optimum. The marked deletion identity, bottom
balance, plateau and perturbation estimates are functional hypotheses.
-/

open MeasureTheory Set
open scoped unitInterval
namespace Colouring.Sharp

noncomputable section
open Colouring.Continuum

/-- Raw identity for the remaining rule after deleting the first d
ranks, with the C11 vanishing traces. -/
def Deletion (q t d : ℝ) : Prop :=
  ∃ (s : I) (f : Tree.Event), (s:ℝ) = d ∧ MeasurableSet f ∧
    f ⊆ Ioc s 1 ×ˢ Ioc s 1 ×ˢ Ioc s 1 ∧
      (1-d)*Tree.M f - Tree.J f =
      (1-d)/3 + 8*gamma*(1-d)^4 - (1-d)*d +
        (1-d)*d*(d*(1-q)+d*(1-t)) - (d*(1-q))*(d*(1-t))

/-- The deletion comparison needs only the already verified 13/54
inequality at the rescaled length. -/
theorem Deletion.estimate {q t d : ℝ} (h : Deletion q t d) (hd : d < 1) :
    gamma ≤ 5/864+d^2/(8*(1-d)^4)*((q-d)*(t-d)+2*(1-d)*d/3) := by
  obtain ⟨s,f,hs,hf,hsub,he⟩ := h
  have hp : 0 < 1-d := sub_pos.mpr hd
  have hs' : s < 1 := unitInterval.coe_lt_one.mp (hs.trans_lt hd)
  obtain ⟨g,hg,hm,hj⟩ := Tree.unscale hs' hf hsub
  rw [hs] at hm hj
  have hl := unitInterval_rule_of_finite 7 finite_bound (decoder_meas hg).nullMeasurable
  rw [decoder_score hg] at hl
  rw [hm,hj] at he
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hl (pow_pos hp 4).le]

/-- Entry to the scalar contact results. No tree optimality assumption. -/
theorem contact_bounds {q t d A B J : ℝ} (hd : 0.08499 < d) (hd' : d ≤ 1/9)
    (ho : t ≤ q) (hb : BottomBalance d q t A B J) (hdel : Deletion q t d) :
    12/137 < d ∧ 0.242 < t ∧ q < 0.518 ∧ (q+t)/2 < 0.426 ∧
    (d ≤ 0.09845 → 0.262 < t) ∧ gamma ≤ 310405/50937984 ∧
    ∃ k, BinaryMinimum gamma k := by
  have h0 : 0 < d := by linarith
  have h1 : d < 1 := by linarith
  have he := hdel.estimate h1
  obtain ⟨ha,hb',hc,hd'',he'⟩ := deletion_bounds h0 hd' ho hb gamma_lower he
  exact ⟨ha,hb',hc,hd'',he',coefficient_cap h0 h1 hb he,
    binary_minimum_of_deletion h0 h1 hb gamma_lower he⟩

theorem BinaryMinimum.attainable {k : ℝ} (h : BinaryMinimum gamma k) :
    binary gamma k ∈ uniformScores ∧
      completedIidOptimum (volume : Measure I) ≤ binary gamma k := by
  have he := Tree.envelope_feasible (k := k) (by linarith [h.lower]) (by linarith [h.upper])
  obtain ⟨_,_,_,hl,_⟩ := attainment
  exact ⟨he,hl.csInf_eq.le.trans (hl.2 he)⟩

/-- E03 score conclusion in the equal-cut branch, with precisely the
plateau and reweighting inequalities used by the scalar argument. -/
theorem equal_optimum {w E D s j H A k : ℝ} (h : BinaryMinimum gamma k)
    (hp : Plateau w w (1-2*w) E D s)
    (hm : j+H = κ₀) (hj : j = base w*s^2)
    (hc : H ≤ base w*(-(E+D)^2/4+2*(E+D)*(1-s)+(1+w/(1-2*w)*(E+D))*(1-s)^2))
    (ha : 0 ≤ A) (h₁ : A ≤ 5*((base w-j)/w))
    (h₂ : A ≤ (base w-j)/w + 12*A^2)
    (h₃ : binary gamma (1-2*w) - completedIidOptimum (volume : Measure I) ≤
      (1+(w/(1-2*w))/2+(w/(1-2*w))^2)*A^2) :
    w = (1-k)/2 ∧ A = 0 ∧ H = 0 ∧ completedIidOptimum (volume : Measure I) = binary gamma k := by
  obtain ⟨_,_,_,_,hl,hu⟩ := hp.localization
  have hw := hp.positive
  have hk := hp.room
  have hs := hp.score
  rw [div_le_iff₀ (by positivity)] at hs
  have hd := hp.deficit
  have hE := hp.e0
  have hD := hp.d0
  have he : EqualPlateau w j H (1-s) (E+D) := by
    refine ⟨sub_nonneg.mpr hp.s1,sub_le_self _ hp.s0,add_nonneg hE hD,?_,?_,?_,hc⟩
    · rwa [sub_sub_cancel]
    · unfold base at *
      linarith only [hm,hj,hd,mul_nonneg hk.le (sq_nonneg (w*E-w*D-(w-w)/2)),
        (show 0 ≤ (1-2*w)*(w*E)*(w*D) from mul_nonneg (mul_nonneg hk.le
          (mul_nonneg hw.le hE)) (mul_nonneg hw.le hD))]
    · rw [hm,hj]
      unfold base
      linarith only [hs]
  exact equal_rigidity h (by linarith) (by linarith) ha h.attainable.2 hm he h₁ h₂ h₃

end
end Colouring.Sharp
