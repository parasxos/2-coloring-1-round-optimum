module

public import StrictPlateauSum

@[expose] public section


/-! P01. Split the core at an arbitrary rank and charge its two
opposite heights against the two inverse integrals. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau
variable {f : Rule}

def charge (f : Rule) (c i : I) := curveProduct f i - A f i*B f i +
    A f i*a f c + B f i*b f c

lemma charge_int (h : Selected f) (c : I) : Integrable (charge f c) volume :=
  (((curve_int h.alt).sub (int_mul (mA f) (mB f) (A_box f) (B_box f))).add
    ((int_unit (mA f) (A_box f)).mul_const _)).add ((int_unit (mB f) (B_box f)).mul_const _)

lemma charge_core (h : Selected f) (c : I) :
    (∫ i in core f, charge f c i) = H f - right (flipOuter f) - right f +
      X f*a f c + Y f*b f c := by
  have i₁ := (curve_int h.alt).integrableOn (s:=core f)
  have i₂ := (int_mul (mA f) (mB f) (A_box f) (B_box f)).integrableOn (s:=core f)
  have i₃ := ((int_unit (mA f) (A_box f)).mul_const (a f c)).integrableOn (s:=core f)
  have i₄ := ((int_unit (mB f) (B_box f)).mul_const (b f c)).integrableOn (s:=core f)
  unfold charge X Y
  erw [integral_add ((i₁.sub i₂).add i₃) i₄,integral_add (i₁.sub i₂) i₃,integral_sub i₁ i₂,
    integral_mul_const,integral_mul_const,← core_j h]
  linarith only [h.identity,decomposition h]

lemma charge_left (h : Selected f) {i c : I} (hi : i ∈ core f) (hc : i ≤ c) :
    charge f c i ≤ t f*b f c := by
  obtain ⟨_,p,_,r,_⟩ := core_bounds h hi
  have ha : a f c ≤ a f i := tailWidth_anti h.alt hc
  have hb : b f i ≤ b f c := tailWidth_anti (flipOuter_alt h.alt)
    (unitInterval.symm_le_symm.mpr hc)
  rw [charge,curve]
  linarith only [mul_le_mul_of_nonneg_left ha (A_box f i).1,
    mul_le_mul_of_nonneg_right r (b_box f i).1,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p)]

lemma charge_right (h : Selected f) {i c : I} (hi : i ∈ core f) (hc : c ≤ i) :
    charge f c i ≤ q f*a f c := by
  obtain ⟨p,_,_,_,_,r⟩ := core_bounds h hi
  have ha : a f i ≤ a f c := tailWidth_anti h.alt hc
  have hb : b f c ≤ b f i := tailWidth_anti (flipOuter_alt h.alt)
    (unitInterval.symm_le_symm.mpr hc)
  rw [charge,curve]
  linarith only [mul_le_mul_of_nonneg_left hb (B_box f i).1,
    mul_le_mul_of_nonneg_right r (a_box f i).1,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr p)]

theorem middle_split (h : Selected f) {c : I} (hc : c ∈ Icc (lowerCut f) (edge f)) :
    H f + (X f-q f*((edge f:ℝ)-c))*a f c + (Y f-t f*((c:ℝ)-q f))*b f c ≤
      right (flipOuter f)+right f := by
  have ia := charge_int h c
  have hl := setIntegral_mono_on ia.integrableOn (integrable_const (t f*b f c))
    (measurableSet_Ioo (a:=lowerCut f) (b:=c))
    (fun i hi => charge_left h ⟨hi.1,hi.2.trans_le hc.2⟩ hi.2.le)
  have hr := setIntegral_mono_on ia.integrableOn (integrable_const (q f*a f c))
    (measurableSet_Ioo (a:=c) (b:=edge f))
    (fun i hi => charge_right h ⟨hc.1.trans_lt hi.1,hi.2⟩ hi.1.le)
  rw [setIntegral_const,smul_eq_mul,massIoo hc.1] at hl
  rw [setIntegral_const,smul_eq_mul,massIoo hc.2] at hr
  have he := charge_core h c
  rw [core,split_interval ia hc.1 hc.2] at he
  unfold q at *
  linarith only [he,hl,hr]

#print axioms middle_split
end Colouring.Continuum.ZPlateau
