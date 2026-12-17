module

public import SharpSupportActual

@[expose] public section


/-! W04. The enlarged missing border removes the low-column
allowance in the Euler bound, including the cube charge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


def Bottom (g:Rule) (l:I) : Prop :=
  ∀ᵐ y:I, y∈arm g l → height g l+Large.gap g ≤ nA g l y
def Fixed (g:Rule) (l:I) : Prop :=
  ∀ᵐ y:I, y∈Arms.H g l (height g l) → P₀ g l y = cols g l

include a b c
theorem low_sharp (hm:Bottom g l) :
    (∫ v in arm g l ×ˢ Strip.band g,column g h l v) +
      (∫ v in Strip.band g ×ˢ Strip.band g,cube g h l v) ≤
      Large.gap g*(β g l*(2*Large.gap g*(height g l+Large.gap g))) := by
  have hh := c.blocks.meas
  have h₁ := column_bd g l hh
  have h₂ := (Bounded.const (tariff g l)).mul (omitB_bd g hh)
  have he : ∀ᵐ v:Pair,v.1∈arm g l → v.2∈Strip.band g →
      column g h l v+tariff g l*omitB g h v ≤ 2*Large.gap g*(height g l+Large.gap g) := by
    filter_upwards [low_joint a c (first_width a b c),measurePreserving_fst.quasiMeasurePreserving.ae
      hm] with v hv hy h₁ h₂
    have hu := hv h₁ h₂
    have hd := outX_bounds g hh a.term.sel v
    rw [max_eq_right (by linarith only [hd.1,hy h₁] :
      height g l+Large.gap g-nA g l v.1-2*outX g h v ≤ 0),mul_zero,add_zero] at hu
    have hl := width_p a c
    have hq : tariff g l ≤ 2*(height g l+Large.gap g) := by
      unfold tariff
      rw [div_le_iff₀ (β_pos a c)]
      linarith only [mul_le_mul_of_nonneg_right (second_width a b c) hl.le,
        mul_pos (gap_p a) hl]
    unfold omitB
    linarith only [hu,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hd.2)]
  have hs := column_average a.term.sel (H_meas ..)
    (h₁.add h₂) (Bounded.const _) he
  rw [integral_add h₁.int.integrableOn h₂.int.integrableOn,integral_const_mul,
    setIntegral_const,smul_eq_mul,arm_mass a c] at hs
  exact (add_le_add_right (cube_allowance a c) _).trans hs

omit b in
lemma R_top (hf:Fixed g l) : (∫ x in Arms.H g l (height g l),R g l x)=0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
  filter_upwards [hf] with x hx h
  have hw := R_box a c h.1
  rw [hx h,sub_self] at hw
  exact le_antisymm hw.2 hw.1

#print axioms low_sharp
#print axioms R_top
end Colouring.Continuum.Residual.Mark
