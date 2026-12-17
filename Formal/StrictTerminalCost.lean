module

public import StrictTerminalMargin

@[expose] public section


/-! P09. The change in the two top traces is nonnegative. Strict
positivity of its coefficients makes the traces invariant. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ZPlateau
variable {f : Rule} {e X m : I}

def cost (f : Rule) (x : I) := a f x*b f x - (A f x*a f x + ZPlateau.B f x*b f x)

lemma cost_int (h : Selected f) : Integrable (cost f) volume :=
  (int_mul (ma h.alt) (mb h.alt) (a_box f) (b_box f)).sub
    ((int_mul (mA f) (ma h.alt) (A_box f) (a_box f)).add
      (int_mul (mB f) (mb h.alt) (B_box f) (b_box f)))

lemma cost_total (h : Selected f) : (∫ x, cost f x) = H f := by
  have i₁ := int_mul (ma h.alt) (mb h.alt) (a_box f) (b_box f)
  have i₂ := int_mul (mA f) (ma h.alt) (A_box f) (a_box f)
  have i₃ := int_mul (mB f) (mb h.alt) (B_box f) (b_box f)
  have he : mean (flipTies f)-2*agreement volume f = ∫ x, a f x*b f x :=
    top_law h.meas h.alt h.min
  unfold cost H
  erw [integral_sub i₁ (i₂.add i₃),integral_add i₂ i₃,← he,← flip_cost h]
  ring

lemma one_change (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    {x : I} (hx : x ≠ m) (hx' : (x:ℝ) ≠ upperCut f) :
    A (terminalRule f m) x * a (terminalRule f m) x = A f x * a (terminalRule f m) x ∧
    a f x ≤ a (terminalRule f m) x ∧
    (a f x < a (terminalRule f m) x → (x:ℝ) < upperCut f ∧ m < upperTrace f x) := by
  have e : a (terminalRule f m) x = 1-(clampAt m (upperTrace f x):ℝ) := by
    unfold a tailWidth
    rw [trace_term ha hm hu]
  rw [e]
  by_cases hh : upperTrace f x = 1
  · simp [clampAt,a,tailWidth,hh]
  have hl := hx'.lt_or_gt.resolve_right (fun h => hh (upper_after_cut ha h))
  rw [inv_early ha hm hu (hl.trans_le hu)]
  simp only [clampAt,ite_eq_right hh,a,tailWidth]
  refine ⟨trivial,sub_le_sub_left (min_le_left _ _) _,fun h => ⟨hl,?_⟩⟩
  apply lt_of_not_ge
  intro hn
  rw [min_eq_left hn] at h
  exact h.false

private lemma calc_cost {A B a b c d : ℝ} (hl : a ≤ c) (hr : b ≤ d)
    (hu : a < c → A < b) (hv : b < d → B < a) :
    a*b-(A*a+B*b) ≤ c*d-(A*c+B*d) ∧
    (c*d-(A*c+B*d) = a*b-(A*a+B*b) → a = c ∧ b = d) := by
  have hl' : 0 ≤ (c-a)*(b-A) := by
    rcases hl.eq_or_lt with h|h
    · simp [h]
    exact (mul_pos (sub_pos.mpr h) (sub_pos.mpr (hu h))).le
  have hr' : 0 ≤ (d-b)*(a-B) := by
    rcases hr.eq_or_lt with h|h
    · simp [h]
    exact (mul_pos (sub_pos.mpr h) (sub_pos.mpr (hv h))).le
  have hd := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  refine ⟨by linarith only [hl',hr',hd],fun he => ⟨?_,?_⟩⟩
  · apply hl.eq_or_lt.resolve_right
    intro h
    linarith only [he,hr',hd,mul_pos (sub_pos.mpr h) (sub_pos.mpr (hu h))]
  apply hr.eq_or_lt.resolve_right
  intro h
  linarith only [he,hl',hd,mul_pos (sub_pos.mpr h) (sub_pos.mpr (hv h))]

lemma change (h : ProjectionEstimates f e X m) :
    ∀ᵐ x, cost f x ≤ cost (terminalRule f m) x ∧
      (cost (terminalRule f m) x = cost f x →
        a f x = a (terminalRule f m) x ∧ b f x = b (terminalRule f m) x) := by
  have he (g : Rule) : ∀ᵐ x : I, x ≠ m ∧ (x:ℝ) ≠ upperCut g :=
    (volume.ae_ne m).and ((volume.ae_ne (⟨upperCut g,upperCut_box g⟩:I)).mono
      fun _ hh h' => hh (Subtype.ext h'))
  filter_upwards [left_margin h,right_margin h,he f,
    unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae (he (flipOuter f))]
    with x hl hr h₁ h₂
  obtain ⟨ea,la,sa⟩ := one_change h.sel.alt h.high (left_cut h) h₁.1 h₁.2
  have hev := one_change (flipOuter_alt h.sel.alt) h.high h.above h₂.1 h₂.2
  rw [terminal_symm] at hev
  obtain ⟨eb,lb,sb⟩ := hev
  change ZPlateau.B (terminalRule f m) x * b (terminalRule f m) x =
    ZPlateau.B f x * b (terminalRule f m) x at eb
  unfold cost
  rw [ea,eb]
  exact calc_cost la lb (fun u => hl (sa u).1 (sa u).2) (fun u => hr (sb u).1 (sb u).2)

lemma trace_eq (h : ProjectionEstimates f e X m) :
    (∀ᵐ x, upperTrace (terminalRule f m) x = upperTrace f x) ∧
    (∀ᵐ y, upperTrace (flipOuter (terminalRule f m)) y = upperTrace (flipOuter f) y) := by
  let g := terminalRule f m
  have hg := terminal_sel h
  have hc := change h
  have hn : 0 ≤ᵐ[volume] fun x => cost g x - cost f x := hc.mono fun _ hx => sub_nonneg.mpr hx.1
  have eq : H g = H f := by
    unfold H
    rw [show mean g = mean f from congrArg Prod.snd (terminal_min h),hg.score,h.sel.score]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((cost_int hg).sub (cost_int h.sel))).mp
    (by rw [integral_sub (cost_int hg) (cost_int h.sel),cost_total hg,cost_total h.sel,eq,sub_self])
  have he := (hc.and hz).mono fun _ x => x.1.2 (sub_eq_zero.mp x.2)
  constructor
  · exact he.mono fun _ e => Subtype.ext (sub_right_inj.mp e.1).symm
  filter_upwards [unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae he] with y hy
  have hh : upperTrace (flipOuter (terminalRule f m)) (σ (σ y)) =
      upperTrace (flipOuter f) (σ (σ y)) := Subtype.ext (sub_right_inj.mp hy.2).symm
  simpa using hh

#print axioms trace_eq
end Colouring.Continuum.Terminal
