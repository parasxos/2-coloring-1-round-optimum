module

public import StrictLowFinal
public import TreeEndpoints

@[expose] public section


/-! P15. A central rank above the plateau cut pays at least the
terminal length. The other part of the mixed contraction stops at
that same cut. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
open Collapse (Bounded bbits)
variable {f : Rule} {x y m : I}

lemma high_price (a : Terminal f m) :
    ∀ᵐ y : I, ∀ᵐ z : I, upperCut f < (z:ℝ) → 1-(m:ℝ) ≤ D f z y := by
  have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae a.outgoing_floor
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,volume.ae_ne (1:I)] with y hy hn
  filter_upwards [hy] with z hz
  intro hl
  refine hz.resolve_left (fun h => ?_)
  have hv : upperTrace f z ≤ y := le_of_outDeg_zero a.sel.alt h
  rw [upper_after_cut a.sel.alt hl] at hv
  exact hn (le_antisymm y.2.2 hv)

lemma HighAt.mix_KZ_bound (hy : HighAt f y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {c : ℝ} (hc : ∀ᵐ z : I, upperCut f < (z:ℝ) → c ≤ D f z y) :
    ∀ᵐ x : I, x < lowerCut f → K f x y + Z f x y ≤
      2 - (∫ z, N f z x) - (∫ z, D f z x) - c*max ((upperTrace f x:ℝ)-upperCut f) 0 := by
  filter_upwards [hy.sections,hy.zero hf ha,full_after hf ha h] with x hx hd hn
  intro l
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
  have h₃ : Z f x y ≤ 1 - (∫ z, D f z x) - c*max ((upperTrace f x:ℝ)-upperCut f) 0 := by
    have hi := ((N_bd hf).comp (show Measurable (fun z : I => (x,z)) by fun_prop)).int
    have hu : (∫ z, (1:ℝ)-N f x z) = 1-∫ z, D f z x := by
      rw [integral_sub (integrable_const _) hi,N_D hf]
      simp
    have hD := ((D_bd hf).comp (show Measurable (fun z : I => (z,y)) by fun_prop))
    have hW : Bounded (fun z => W f x z y) := (bbits hf).comp (by fun_prop)
    have hN : Bounded (fun z => N f x z) := (N_bd hf).comp (measurable_const (a:=x) |>.prodMk measurable_id)
    let R := Ioo (highRank f) (upperTrace f x)
    have hc' : (∫ z, R.indicator (fun _ => c) z) = c*max ((upperTrace f x:ℝ)-upperCut f) 0 := by
      rw [integral_indicator (show MeasurableSet R from measurableSet_Ioo),
        setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ioo,
        ENNReal.toReal_ofReal',mul_comm]
      rfl
    rw [← hu,← hc']
    erw [← integral_sub ((integrable_const (1:ℝ)).sub hi)
      ((integrable_const _).indicator (show MeasurableSet R from measurableSet_Ioo))]
    refine integral_mono_ae (hW.mul (((Bounded.const 1).sub hN).sub hD)).int
      (((integrable_const _).sub hi).sub ((integrable_const _).indicator measurableSet_Ioo)) ?_
    filter_upwards [hx.1,hc,hn l,volume.ae_ne (upperTrace f x)] with z hz hh hp hn'
    change W f x z y * (1-N f x z-D f z y) ≤ 1-N f x z - R.indicator (fun _ => c) z
    rcases lt_or_gt_of_ne hn' with h'|h'
    · rw [W_one (hz.mpr h'),one_mul]
      apply sub_le_sub_left
      by_cases hR : z ∈ R
      · rw [indicator_of_mem hR]
        exact hh hR.1
      rw [indicator_of_notMem hR]
      exact measureReal_nonneg
    rw [W_zero (mt hz.mp h'.not_gt),hp h',sub_self,zero_mul,indicator_of_notMem
      (show z ∉ R from fun e => h'.not_gt e.2),sub_zero]
  rw [K,hd h₀,he,h₁,h₂]
  linarith only [h₃]

#print axioms HighAt.mix_KZ_bound
end Colouring.Continuum.Hessian
