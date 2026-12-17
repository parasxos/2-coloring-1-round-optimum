module

public import SharpStripWeights

@[expose] public section


/-! A07. Accumulated excess for the last trace. The paid excess is
controlled both by its total mass and by how far the full rows
extend beyond the reflected upper cut. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Shell
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l z : I} {p : Blocks} {w₀ w₁ : I → ℝ}
  (d : Shell f g l w₀ w₁)
include d

lemma both : Bounded (w₀+w₁) := d.base.add d.paid

lemma range₀ : ∀ᵐ ξ, ξ ∈ band g → w₀ ξ ∈ Icc 0 (q g-t g) :=
  d.range.mono fun _ h hξ => ⟨(h hξ).1,(le_add_of_nonneg_right (h hξ).2.1).trans (h hξ).2.2.2⟩

lemma range_sum : ∀ᵐ ξ, ξ ∈ band g → (w₀+w₁) ξ ∈ Icc 0 (q g-t g) :=
  d.range.mono fun _ h hξ => ⟨add_nonneg (h hξ).1 (h hξ).2.1,(h hξ).2.2.2⟩

lemma bp (z : I) : 0 ≤ baseExcess g w₀ z :=
  add_nonneg (le_max_right _ _) (sub_nonneg.mpr (C_mono g zero_bd d.base
    (d.range₀.mono fun _ h hξ => (h hξ).1) z))

lemma pp (z : I) : 0 ≤ paidExcess g w₀ w₁ z :=
  sub_nonneg.mpr (C_mono g d.base d.both
    (d.range.mono fun _ h hξ => le_add_of_nonneg_right (h hξ).2.1) z)

lemma tb : 0 ≤ ∫ ξ in band g, w₁ ξ :=
  setIntegral_nonneg_ae measurableSet_Ioo (d.range.mono fun _ h hξ => (h hξ).2.1)

lemma b_bd : Bounded (baseExcess g w₀) := (low_bd g).add ((C_bd g d.base).sub (Z_bd g))
lemma p_bd : Bounded (paidExcess g w₀ w₁) := (C_bd g d.both).sub (C_bd g d.base)

lemma paid_zero (hz : (z:ℝ) ≤ 1-q g) : paidExcess g w₀ w₁ z=0 := by
  have hh : (z:ℝ) ≤ 1-(t g+(q g-t g)) := by linarith only [hz]
  rw [paidExcess,C_zero g (d.range_sum.mono fun _ h hξ => (h hξ).2) hh,
    C_zero g (d.range₀.mono fun _ h hξ => (h hξ).2) hh,sub_zero]

variable (a : Endpoint f g e X s m) (b : Prefix f g h l p)
include a b

theorem base_total :
    (∫ z in J g l, baseExcess g w₀ z) ≤ (t g-l)*rm f+(q g-t g)*vm f := by
  have hh : (∫ ξ in band g, w₀ ξ) ≤ ∫ _ in band g, vm f :=
    setIntegral_mono_on_ae d.base.int.integrableOn (integrable_const _) measurableSet_Ioo
      (d.range.mono fun _ h hξ => (h hξ).2.2.1)
  rw [setIntegral_const,smul_eq_mul,band_mass a.term.sel] at hh
  have hz := C_total a b zero_bd (Eventually.of_forall fun _ _ =>
    ⟨le_rfl,sub_nonneg.mpr (show t g≤q g from a.term.sel.orient)⟩)
  simp only [Pi.zero_apply,integral_zero,add_zero] at hz
  rw [show (∫ z in J g l, baseExcess g w₀ z) = _ from
    integral_add (low_bd g).int.integrableOn ((C_bd g d.base).sub (Z_bd g)).int.integrableOn,
    integral_sub (C_bd g d.base).int.integrableOn (Z_bd g).int.integrableOn,
    C_total a b d.base d.range₀,Z,hz]
  linarith only [hh,low_total a b]

theorem paid_total :
    (∫ z in J g l, paidExcess g w₀ w₁ z) = ∫ ξ in band g, w₁ ξ := by
  unfold paidExcess
  rw [integral_sub (C_bd g d.both).int.integrableOn (C_bd g d.base).int.integrableOn,
    C_total a b d.both d.range_sum,C_total a b d.base d.range₀]
  simp only [Pi.add_apply]
  rw [integral_add d.base.int.integrableOn d.paid.int.integrableOn]
  ring

theorem paid_short :
    (∫ z in F g l, paidExcess g w₀ w₁ z) ≤
      (q g-t g)*max (q g-t g-(u g-rows g l)) 0 := by
  have hr : q g+rows g l ≤ 1 := by
    have hh := rows_cap g (child_gap a b).1.le
    unfold L at hh
    linarith only [hh,(σ l).2.2]
  let r : I := ⟨q g+rows g l,add_nonneg (qpos a.term.sel).le measureReal_nonneg,hr⟩
  let S := Ioc (σ (lowerCut g)) r
  have hd : 0 ≤ q g-t g := sub_nonneg.mpr a.term.sel.orient
  have hm : volume.real S=max (q g-t g-(u g-rows g l)) 0 := by
    rw [measureReal_def,unitInterval.volume_Ioc,← unitInterval.volume_Icc,← measureReal_def,unit_len]
    change max (q g+rows g l-(1-q g)) 0 = _
    rw [u]
    congr 1
    ring
  have hh : (∫ z in F g l, paidExcess g w₀ w₁ z) ≤
      ∫ z in F g l, S.indicator (fun _ => q g-t g) z := by
    refine setIntegral_mono_on d.p_bd.int.integrableOn
      ((integrable_const _).indicator measurableSet_Ioc).integrableOn
      (fullRows_meas (central_bd a.flat.meas l) _ _) ?_
    intro z hz
    rcases le_or_gt (z:ℝ) (1-q g) with h|h
    · rw [d.paid_zero h,indicator_of_notMem (show z∉S from fun he => h.not_gt he.1)]
    have hu : z ≤ r := show (z:ℝ) ≤ q g+rows g l from
      by linarith only [show (z:ℝ)-q g ≤ rows g l from row_location a.flat.meas a.flat.alt hz]
    rw [indicator_of_mem (show z∈S from ⟨h,hu⟩)]
    exact (sub_le_self _ (C_box a.term.sel d.base z).1).trans (C_box a.term.sel d.both z).2
  refine hh.trans ?_
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_comm,
    measureReal_def,Measure.restrict_apply measurableSet_Ioc,← measureReal_def]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono (inter_subset_left :
    S ∩ F g l ⊆ S)).trans_eq hm) hd

#print axioms paid_short
end Colouring.Continuum.Strip.Shell
