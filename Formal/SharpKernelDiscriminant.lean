module

public import SharpKernelAverage
public import TreeEndTransfer

@[expose] public section


/-! P15. Two-sided changes in the low law against the two endpoint
laws. The unknown first moments cancel between the two charges. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open ZPlateau
open Collapse (Bounded)
variable {f : Rule} {s m : I} {g i h : I → ℝ} {S T : Set I}

def highMixed (f : Rule) (s m : I) := ∃ C : ℝ,
  (∀ᵐ p:I×I, p.1<lowerCut (flipOuter f) → m<p.2 →
    F₂ f p.1 p.2+F₂ f p.2 p.1+2*m₁ f p.1 ≤
      C+bCut f*V f p.1-bCut f*V (flipOuter f) p.1 +
        (t f+bCut f)*min (V (flipOuter f) p.1) (upperCut f-q f)) ∧
  (∀ᵐ p:I×I, p.1<s → m<p.2 →
    F₂ f p.1 p.2+F₂ f p.2 p.1+2*m₁ f p.1 = C)

lemma high_difference (hi : Initial f s) (hm : highMixed f s m)
    (hg : Law (Iio (lowerCut (flipOuter f))) g) (hi' : Law (Iio s) i)
    (hh : Law (Ioi m) h) :
    pair f g h - pair f i h ≤ avg i (m₁ f) - avg g (m₁ f) + bCut f*avg g (V f) -
      bCut f*avg g (V (flipOuter f))+(t f+bCut f)*(upperCut f-q f) := by
  obtain ⟨C,h₁,h₂⟩ := hm
  let c := C-12*value f+(t f+bCut f)*(upperCut f-q f)
  let A := fun x => c-m₁ f x+bCut f*V f x-bCut f*V (flipOuter f) x
  have hf := hi.sel.meas
  have ha := hi.sel.alt
  have i₁ := (Bounded.const c).sub (m₁_bd hf)
  have i₂ := (Bounded.const (bCut f)).mul (V_bd ha)
  have i₃ := (Bounded.const (bCut f)).mul (V_bd (flipOuter_alt ha))
  have hl : pair f g h ≤ avg g A + avg h (m₁ f) := by
    refine pair_le hf hg hh ((i₁.add i₂).sub i₃).int (m₁_int hf) ?_
    filter_upwards [h₁] with p hp hx hy
    change kernel f p.1 p.2 ≤ A p.1 + m₁ f p.2
    unfold kernel A c
    linarith only [hp hx hy,mul_le_mul_of_nonneg_left
      (min_le_right (V (flipOuter f) p.1) (upperCut f-q f))
      (add_nonneg (tpos hi.sel).le (bCut_box f).1)]
  have hr := pair_ge hf hi' hh (a:=fun x => C-12*value f-m₁ f x)
    ((integrable_const _).sub (m₁_int hf)) (m₁_int hf) (by
      filter_upwards [h₂] with p hp hx hy
      unfold kernel
      linarith only [hp hx hy])
  unfold A at hl
  rw [avg_sub hg.bd (i₁.add i₂).int i₃.int,avg_add hg.bd i₁.int i₂.int,
    avg_sub hg.bd (integrable_const _) (m₁_int hf),avg_const,hg.total,avg_smul,avg_smul] at hl
  rw [avg_sub hi'.bd (integrable_const _) (m₁_int hf),avg_const,hi'.total] at hr
  unfold c at hl
  linarith only [hl,hr]

lemma endpoint_laws (hs : 0 < s) (hm : s ≤ σ m) :
    ∃ i h : I → ℝ, Law (Iio s) i ∧ Law (Ioi m) h ∧
      endWeight s = fun x => (s:ℝ)*(i+h) x := by
  have h₁ : volume.real (Iio s) = (s:ℝ) := massIio s
  have h₂ : volume.real (Ioi (σ s)) = (s:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr (σ s).2.2)]
    exact sub_sub_cancel _ _
  have hh : m ≤ σ s := by rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]; exact hm
  refine ⟨uniform (Iio s),uniform (Ioi (σ s)),uniform_law measurableSet_Iio
    (by rw [h₁];exact hs) subset_rfl,uniform_law measurableSet_Ioi (by rw [h₂];exact hs)
      (Ioi_subset_Ioi hh),?_⟩
  funext x
  have hp : (s:ℝ) ≠ 0 := (show (0:ℝ)<s from hs).ne'
  simp only [endWeight,uniform,Pi.add_apply,indicator,h₁,h₂,Pi.one_apply,mul_add]
  split_ifs <;> simp [hp]

lemma endpoint_scale (hf : Measurable f) (hi : Law S i) (hh : Law T h)
    (he : endWeight s = fun x => (s:ℝ)*(i+h) x) :
    Tree.quadratic 1 (event f) (endWeight s) =
      (s:ℝ)^2*Tree.quadratic 1 (event f) (i+h) := by
  have hb : Bounded (i+h) := hi.bd.add hh.bd
  have hw : Bounded (endWeight s) := he.symm ▸ ((Bounded.const (s:ℝ)).mul hb)
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_left_comm 2, kernel_quad hf (dir hw),kernel_quad hf (dir hb),← integral_const_mul,he]
  apply integral_congr_ae
  filter_upwards with p
  ring

set_option maxHeartbeats 600000 in
theorem mixed_discriminant (a : FlatLow f s) (hi : Initial f s)
    (hm : highMixed f s m) (hs : s ≤ σ m)
    (hg : Law (Iio (lowerCut (flipOuter f))) g)
    {α β C : ℝ} (hα : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost f x ≤ α * V f x)
    (hβ : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost (flipOuter f) x ≤ β * V (flipOuter f) x)
    (he : Tree.quadratic 1 (event f) (endWeight s) = (s:ℝ)^2 * (-C)) :
    let v := avg g (V f)
    let r := avg g (V (flipOuter f))
    let w := t f+bCut f
    let z := q f-bCut f
    let P := upperCut f-q f
    max ((z-α)*v+(w-β)*r-w*P) 0 ^ 2 ≤ 4*C*(r*v+α*v+β*r) := by
  obtain ⟨i,h,hi',hh,hw⟩ := endpoint_laws hi.pos hs
  have he' := endpoint_scale a.meas hi' hh hw
  have hc : Tree.quadratic 1 (event f) (i+h) = -C :=
    mul_left_cancel₀ (pow_ne_zero 2 (show (s:ℝ) ≠ 0 from (show (0:ℝ)<s from hi.pos).ne'))
      (he'.symm.trans he)
  have hw' : Bounded (i+h) := hi'.bd.add hh.bd
  have hd : Bounded (g-i) := hg.bd.sub hi'.bd
  have hC : 0 ≤ C := neg_nonpos.mp (hc.symm.trans_le
    (hi.sel.best.quadratic_nonpos (event_meas a.meas) (dir hw')))
  have heq : 2*Tree.quadratic 1 (event f) (g-i) = pair f (g-i) (g-i) :=
    kernel_quad a.meas (dir hd)
  have hep : 2*Tree.polar 1 (event f) (g-i) (i+h) = pair f (g-i) (i+h) :=
    kernel_polar a.meas (dir hd) (dir hw')
  rw [pair_sub_left a.meas hg.bd hi'.bd hd,pair_sub_right a.meas hg.bd hg.bd hi'.bd,
    pair_sub_right a.meas hi'.bd hg.bd hi'.bd,pair_symm f i g] at heq
  rw [pair_sub_left a.meas hg.bd hi'.bd hw',pair_add_right a.meas hg.bd hi'.bd hh.bd,
    pair_add_right a.meas hi'.bd hi'.bd hh.bd] at hep
  have h₁ := low_self a hi.sel.orient hg
  have h₂ := low_self a hi.sel.orient (hi'.enlarge (Iio_subset_Iio hi.low))
  have h₃ := low_initial a hi hg hi' hα hβ
  have h₄ := high_difference hi hm hg hi' hh
  rw [(avg_initial_zero hi hi').1,(avg_initial_zero hi hi').2] at h₂
  let v := avg g (V f)
  let r := avg g (V (flipOuter f))
  let w := t f+bCut f
  let z := q f-bCut f
  let P := upperCut f-q f
  have he₁ : -Tree.quadratic 1 (event f) (g-i) ≤ r*v+α*v+β*r := by
    unfold v r
    linarith only [heq,h₁,h₂,h₃]
  have he₂ : (z-α)*v+(w-β)*r-w*P ≤ -2*Tree.polar 1 (event f) (g-i) (i+h) := by
    unfold z w P v r
    linarith only [hep,h₂,h₃,h₄]
  have hd' := hi.sel.best.discriminant (event_meas a.meas) (dir hd) (dir hw')
  rw [hc] at hd'
  have hu : max ((z-α)*v+(w-β)*r-w*P) 0 ≤ |-2*Tree.polar 1 (event f) (g-i) (i+h)| :=
    max_le (he₂.trans (le_abs_self _)) (abs_nonneg _)
  have hu' := pow_le_pow_left₀ (le_max_right _ _) hu 2
  rw [sq_abs] at hu'
  change max ((z-α)*v+(w-β)*r-w*P) 0 ^ 2 ≤ 4*C*(r*v+α*v+β*r)
  linarith only [hu',hd',mul_le_mul_of_nonneg_left he₁ hC]

#print axioms mixed_discriminant
end Colouring.Continuum.Hessian
