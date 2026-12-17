module

public import TreeKernelCommon

@[expose] public section


/-! Adjacent and central contractions of a low rank and a terminal rank. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau Collapse

variable {f : Rule} {x y : I}

lemma HighAt.mix_KZ (hy : HighAt f y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : I, x < lowerCut f → (upperTrace f x:ℝ) ≤ upperCut f →
      K f x y + Z f x y = 2 - (∫ z, N f z x) - (∫ z, D f z x) := by
  filter_upwards [hy.sections,hy.zero hf ha,full_after hf ha h] with x hx hd hn
  intro l r
  have h₀ : (x:ℝ) < upperCut f := lt_of_lt_of_le l (upper_cut_ge hf ha h)
  have he : N f x y = 1 := by
    rw [← N_integral hf]
    have h₁ : ∀ᵐ z, W f z x y = 1 := (hx.2 l).mono fun _ hz => W_one hz
    rw [integral_congr_ae h₁]
    simp
  have h₁ : charge f x y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [mass_zero_ae (u:=fun z => f (x,y,z)) (hd h₀)] with z hz
    rw [W_zero (show f (x,y,z) ≠ true from by simp [hz]),zero_mul]; rfl
  have h₂ : charge (flipOuter f) y x = ∫ z, N f z x := by
    apply integral_congr_ae
    filter_upwards [hx.2 l] with z hz
    change W f z x y * N f z x = _
    rw [W_one hz,one_mul]
  have h₃ : Z f x y = 1 - ∫ z, D f z x := by
    have hu : (∫ z, (1:ℝ)-N f x z) = 1-∫ z, D f z x := by
      have hi := ((N_bd hf).comp (show Measurable (fun z : I => (x,z)) by fun_prop)).int
      rw [integral_sub (integrable_const _) hi,N_D hf]
      simp
    rw [← hu]
    refine integral_congr_ae ?_
    filter_upwards [hx.1,hy.zero hf ha,hn l,volume.ae_ne (upperTrace f x)] with z hz hh hp hn'
    rcases lt_or_gt_of_ne hn' with h'|h'
    · have hq : (z:ℝ) < upperCut f := lt_of_lt_of_le h' r
      rw [W_one (hz.mpr h'),hh hq,sub_zero,one_mul]
    rw [W_zero (mt hz.mp h'.not_gt),hp h',sub_self,zero_mul]
  rw [K,hd h₀,he,h₁,h₂,h₃]
  ring

lemma HighAt.combo (hy : HighAt f y) (hy' : HighAt (flipOuter f) y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : I, x < lowerCut f → x < lowerCut (flipOuter f) →
      (upperTrace f x:ℝ) ≤ upperCut f →
      (upperTrace (flipOuter f) x:ℝ) ≤ upperCut (flipOuter f) →
      F₂ f x y + F₂ f y x + 2*m₁ f x =
        4 + ((∫ z, D f x z)-outer f x y) +
          ((∫ z, D (flipOuter f) x z)-outer (flipOuter f) x y) := by
  filter_upwards [hy.mix_KZ hf ha h,hy'.mix_KZ (flipOuter_meas hf)
    (flipOuter_alt ha) (flipOuter_minimal hf h)] with x he ho
  intro lx ly hr hv
  have eq := ho ly hv
  change K (flipOuter f) x y+Z (flipOuter f) x y =
    2-(∫ z, D f x z)-(∫ z, N f x z) at eq
  rw [N_D hf] at eq
  rw [← F_flip f y x,F₂,F₂,he lx hr,eq,m₁]
  change _ = 4+_+((∫ z, N f z x)-_)
  ring

end Colouring.Continuum.Hessian
