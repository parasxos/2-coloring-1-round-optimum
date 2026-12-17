module

public import StrictChildWindow

@[expose] public section


/-! E05. The omitted triangle estimate for the actual unnormalized
child at the unrestricted coefficient. Both orientations are available
by applying the result to the original rule or its outer reversal. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

private lemma triangle_rescale {s k α b r L C A M : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hb : b = r/s) (hr : r < s) (hc : C = k*(1-(k+α)/(s-r))) :
    s^3*(A*Real.sqrt (b*L/(k/s*(1-(k/s+α/s)/(1-b))))+M/(α/s)*L) =
      s*A*Real.sqrt (r*(s^4*L)/C)+M/α*(s^4*L) := by
  have he : k/s*(1-(k/s+α/s)/(1-b)) = C/s := by
    have hu := sub_pos.mpr hr
    rw [hb,hc,show 1-r/s=(s-r)/s by field_simp]
    field_simp
  have h : Real.sqrt (r*(s^4*L)/C) = s^2*Real.sqrt (b*L/(C/s)) := by
    rw [← Real.sqrt_sq (sq_nonneg s),← Real.sqrt_mul (sq_nonneg _),hb]
    congr 1
    rw [div_div_eq_mul_div]
    field_simp
  rw [he,h]
  field_simp

def mass (W : I → ℝ) (q : I) := ∫ z in Ioc q (1:I), W z

theorem high_triangle {f : Rule} {q r : I} {k α : ℝ} {W : I → ℝ}
    (hf : Measurable f) (ha : Alternating f)
    (hw : Measurable W) (hw' : ∀ z, W z ∈ Icc 0 (q:ℝ))
    (hk : 0 < k) (hα : 0 < α)
    (hl : 1.21*k ≤ 1-(q:ℝ)-r) (hu : k+α < 1-(q:ℝ)-r) :
    let l := 1-(q:ℝ)-r
    let C₀ := k*(1-(k+α)/l)
    let M₀ := max (q:ℝ) (mass W q/l)
    highTriangle f W q r ≤ mass W q*Real.sqrt ((r:ℝ)*highLoss f q k/C₀) +
      M₀/α*highLoss f q k := by
  let s := 1-(q:ℝ)
  have hr : (r:ℝ) < s := by unfold s; linarith
  have hs : 0 < s := r.2.1.trans_lt hr
  have hq : q < 1 := unitInterval.coe_lt_one.mp (sub_pos.mp hs)
  let b : I := ⟨(r:ℝ)/s,div_nonneg r.2.1 hs.le, (div_le_one hs).mpr hr.le⟩
  let M₀ := max (q:ℝ) (mass W q/(s-r))
  let C₀ := k*(1-(k+α)/(s-r))
  let V := W ∘ rank hq
  have hb : b < 1 := unitInterval.coe_lt_one.mp ((div_lt_one hs).mpr hr)
  have e : rank hq b = σ r := by
    apply Subtype.ext
    rw [rank_val]
    exact congrArg (fun x => 1-x) (mul_div_cancel₀ _ hs.ne')
  have nv : ∀ z, 0 ≤ V z := fun _ => (hw' _).1
  have iv : Integrable V volume :=
    Integrable.of_bound (hw.comp (rank_meas hq)).aestronglyMeasurable (q:ℝ)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (nv z)]; exact (hw' _).2)
  have mv : ∀ z, V z ≤ M₀ := fun _ => (hw' _).2.trans (le_max_left _ _)
  have ev : mass W q = s*(∫ z, V z) := rank_integral hq hw
  have l : s*(1-(b:ℝ)) = s-(r:ℝ) := by
    change s*(1-(r:ℝ)/s) = _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hs.ne']
  have wh : (∫ z, V z) ≤ M₀*(1-(b:ℝ)) := by
    apply le_of_mul_le_mul_left _ hs
    rw [← ev,mul_left_comm,l]
    exact (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
  have h₁ : 1.21*(k/s) ≤ 1-(b:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hs,mul_comm (1-_),l]
    exact hl
  have h₂ : k/s+α/s < 1-(b:ℝ) := by
    rw [← add_div,div_lt_iff₀ hs,mul_comm (1-_),l]
    exact hu
  have w := triangle_bound (inward_meas hf hq) (inward_alt ha hq) nv iv mv wh hb
    (div_pos hk hs) (div_pos hα hs) h₁ h₂
  rw [triangle_scale hf hw hq e]
  apply (mul_le_mul_of_nonneg_left w (pow_nonneg hs.le 3)).trans_eq
  change _ = mass W q*Real.sqrt ((r:ℝ)*highLoss f q k/C₀) + M₀/α*highLoss f q k
  rw [loss_scale hf hq,ev]
  exact triangle_rescale hs hα (show (b:ℝ) = r/s from rfl) hr rfl

#print axioms high_triangle
end Colouring.Continuum.Child
