module

public import SharpLargeLocal
public import SharpStripFactor

@[expose] public section


/-! A12. Integrating the three positions gives a corner estimate for
every residual length. There is no stationarity assumption on its restriction. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

abbrev α (g : Rule) (l : I) := Strip.L g l-rows g l
abbrev β (g : Rule) (l : I) := Strip.L g l-cols g l

include a hl
lemma core_le : lowerCut g ≤ σ l := ((left_core a.term.sel).trans hl).le

lemma missing_bound : dM g l ≤ α g l * β g l := by
  have hg := a.flat.meas
  have hh : (∫ y in J g l, M g l y) ≤ ∫ y in J g l, unpaid g l y * β g l := by
    refine setIntegral_mono_on (M_bd hg l).int.integrableOn
      ((unpaid_bd hg l).int.mul_const _).integrableOn measurableSet_Ioo ?_
    intro y hy
    by_cases h : y∈F g l
    · rw [unpaid,indicator_of_mem h,Pi.one_apply,sub_self,zero_mul]
      exact (sub_eq_zero.mpr h.2.symm).le
    rw [unpaid,indicator_of_notMem h,sub_zero,one_mul]
    exact M_le a hy
  rw [integral_mul_const,unpaid_mass hg (core_le a hl)] at hh
  exact hh

include b
lemma band_sum :
    (∫ ξ in Strip.band g, total g l ξ) ≤ gap g * anchor g l +
      gap g*(∫ y in J g l, dA g l y) := by
  have hg := a.flat.meas
  have he : (∫ ξ in Strip.band g, total g l ξ) ≤
      ∫ ξ in Strip.band g, anchor g l + gap g*nA g l ξ :=
    setIntegral_mono_on_ae (total_bd hg l).int.integrableOn
      ((integrable_const _).add ((nA_bd hg l).int.const_mul _).integrableOn)
      measurableSet_Ioo (band_bound a b hl)
  rw [integral_add (integrable_const _) ((nA_bd hg l).int.const_mul _).integrableOn,
    setIntegral_const,smul_eq_mul,band_mass a.term.sel,integral_const_mul,dA_mass a hl] at he
  exact he

lemma main_sum {Y R : ℝ} (hy : ∀ y, y∈J g l → residue f g l y ≤ Y*M g l y + R) :
    (∫ y in J g l, total g l y) + gap g*(∫ y in J g l, dA g l y) ≤
      Strip.L g l*(anchor g l-height g l*gap g+R)+height g l*area f+
      first g l*dM g l+(Y-u g)*dM g l := by
  have hg := a.flat.meas
  let c := anchor g l-height g l*gap g+R
  let I₀ := volume.restrict (J g l)
  have he : Integrable (fun y => height g l*exc g y) I₀ :=
    ((exc_int g).const_mul _).integrableOn
  have hn : Integrable (fun y => first g l*nA g l y) I₀ :=
    ((nA_bd hg l).int.const_mul _).integrableOn
  have hm : Integrable (fun y => (Y-u g)*M g l y) I₀ :=
    ((M_bd hg l).int.const_mul _).integrableOn
  have hd : Integrable (fun y => gap g*dA g l y) I₀ :=
    ((dA_bd hg l).int.const_mul _).integrableOn
  have hce : Integrable (fun y => c+height g l*exc g y) (volume.restrict (J g l)) :=
    (integrable_const _).add he
  have hcen : Integrable (fun y => c+height g l*exc g y+first g l*nA g l y) (volume.restrict (J g l)) :=
    hce.add hn
  have hh : (∫ y in J g l, total g l y+gap g*dA g l y) ≤
      ∫ y in J g l, c+height g l*exc g y+first g l*nA g l y+(Y-u g)*M g l y := by
    apply setIntegral_mono_on_ae ((total_bd hg l).int.integrableOn.add hd)
      (hcen.add hm) measurableSet_Ioo
    filter_upwards [local_bound a b hl] with y h h'
    simp only [Pi.add_apply,c]
    linarith only [h h',hy y h']
  rw [integral_add (total_bd hg l).int.integrableOn hd,integral_const_mul,
    integral_add hcen hm,
    integral_add hce hn,integral_add (integrable_const _) he,
    setIntegral_const,smul_eq_mul,massIoo (core_le a hl),integral_const_mul,
    OneFlat.price_mass a b hl.le,integral_const_mul,integral_const_mul] at hh
  have hw : (∫ y in J g l, nA g l y) = dM g l := missing_col hg _
  rw [hw] at hh
  exact hh

lemma integrated {Y R : ℝ} (hy : ∀ y, y∈J g l → residue f g l y ≤ Y*M g l y + R) :
    trace g l-baseline f g (σ l)-Strip.L g l*R ≤
      -u g*dM g l+first g l*dM g l+Y*dM g l := by
  rw [total_eq a.flat.meas,domain,split_interval (total_bd a.flat.meas l).int
    a.term.sel.orient (core_le a hl)]
  have he : baseline f g (σ l) =
      (Strip.L g l+gap g)*anchor g l-height g l*(gap g*Strip.L g l-area f) := by
    unfold anchor Strip.L gap height baseline
    ring
  rw [he]
  linarith only [main_sum a b hl hy,band_sum a b hl]

lemma trace_corner {Y R : ℝ}
    (hy : ∀ y, y∈J g l → residue f g l y ≤ Y/β g l*M g l y + R)
    (hp : 0 < trace g l-baseline f g (σ l)-Strip.L g l*R) :
    trace g l-baseline f g (σ l)-Strip.L g l*R ≤
      -u g*α g l*β g l+firstPrice (gap g) (height g l) (cols g l) (α g l)*β g l+
      Y*α g l :=
  corner (missing_nonneg a.flat.meas (core_le a hl)) (missing_bound a hl)
    (sub_nonneg.mpr (rows_cap _ (core_le a hl))) (sub_nonneg.mpr (cols_cap _ (core_le a hl)))
    (integrated a b hl hy) hp

#print axioms trace_corner
end Colouring.Continuum.Large
