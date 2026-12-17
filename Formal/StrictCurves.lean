module

public import StrictTopLaw

@[expose] public section

/-!
The unrestricted endpoint functional of endpoint-resume. Its necessity
is established for every alternating minimum-mean optimizer, without a
finite approximation and without assuming any shape for the traces.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

lemma inverseTrace_mono (f : Rule) : Monotone (inverseTrace f) := by
  intro i j hij
  exact measureReal_mono (fun _ hx => le_trans hx hij)

private lemma inv_box (f : Rule) (i : I) : inverseTrace f i ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

private lemma one_box (i : I) : 1-(i:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr i.2.2,sub_le_self _ i.2.1⟩

private lemma prod_int {a b : I → ℝ} (ma : Measurable a) (mb : Measurable b)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) :
    Integrable (fun i => a i*b i) volume := by
  apply Integrable.of_bound (ma.mul mb).aestronglyMeasurable 1
  filter_upwards with i
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (ha i).1 (hb i).1)]
  exact (mul_le_of_le_one_left (hb i).1 (ha i).2).trans (hb i).2

def curveProduct (f : Rule) (i : I) :=
  (inverseTrace f i - (1-(upperTrace (flipOuter f) (σ i):ℝ))) *
  ((upperTrace f i:ℝ) - (1-inverseTrace (flipOuter f) (σ i)))

theorem two_curves {f : Rule} (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    1-4*agreement volume f = ∫ i, curveProduct f i := by
  let A := inverseTrace f
  let B := inverseTrace (flipOuter f)
  let a := fun i => 1-(upperTrace f i:ℝ)
  let b := fun i => 1-(upperTrace (flipOuter f) i:ℝ)
  have mA : Measurable A := (inverseTrace_mono _).measurable
  have mB : Measurable B := (inverseTrace_mono _).measurable
  have ma : Measurable a := measurable_const.sub (upperTrace_mono ha).measurable.subtype_val
  have mb : Measurable b := measurable_const.sub
    (upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val
  have i₁ := prod_int mA (mB.comp unitInterval.measurable_symm) (inv_box _) (fun _ => inv_box _ _)
  have i₂ := prod_int ma (mb.comp unitInterval.measurable_symm)
    (fun _ => one_box _) (fun _ => one_box _)
  have i₃ := prod_int mA ma (inv_box _) (fun _ => one_box _)
  have i₄ := prod_int (mB.comp unitInterval.measurable_symm) (mb.comp unitInterval.measurable_symm)
    (fun _ => inv_box _ _) (fun _ => one_box _)
  have e : curveProduct f = fun i => A i*B (σ i) + a i*b (σ i) - (A i*a i + B (σ i)*b (σ i)) := by
    funext i
    unfold curveProduct A B a b
    ring
  have eq : (∫ i, B (σ i)*b (σ i)) = ∫ i, B i*b i := by
    erw [← integral_map unitInterval.measurePreserving_symm.aemeasurable
      (mB.mul mb).aestronglyMeasurable,unitInterval.measurePreserving_symm.map_eq]
    rfl
  rw [e]
  erw [integral_sub (i₁.add i₂) (i₃.add i₄),integral_add i₁ i₂,integral_add i₃ i₄]
  simp only [Function.comp_apply,eq]
  unfold A B a b
  linarith only [bottom_law hf ha h,top_law hf ha h,flip_mean_inverses hf ha h]

#print axioms two_curves
end Colouring.Continuum
