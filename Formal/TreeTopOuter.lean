module

public import TreeTopActions

@[expose] public section


/-!
C06. The two exterior actions of the last type omit precisely the zero
degree sections. Integrating the signed correction uses top_inverse.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Action
open Colouring.Tree

def hiR (f : Rule) := {p : Pair | (outDeg f p:ℝ) ≠ 0}
def hiL (f : Rule) := Prod.swap ⁻¹' hiR (flipOuter f)
def hiC (f : Rule) := {p | threshold f p = 1}
def correction (τ : ℝ) (f : Rule) :=
  ∫ x, tailWidth f x * (1-τ-inverseTrace f x)

variable {f : Rule} {τ : ℝ}

lemma hiR_meas (hf : Measurable f) : MeasurableSet (hiR f) :=
  (measurableSet_eq_fun (outDeg_meas hf).subtype_val measurable_const).compl
lemma hiL_meas (hf : Measurable f) : MeasurableSet (hiL f) :=
  (hiR_meas (flipOuter_meas hf)).preimage measurable_swap
lemma hiC_meas (hf : Measurable f) : MeasurableSet (hiC f) :=
  measurableSet_eq_fun (threshold_meas hf) measurable_const

lemma lastR (ha : Alternating f) (x y : I) : (Tree.top f).R x y = true ↔ (x,y) ∈ hiR f := by
  simp only [Tree.top,someOn,decide_eq_true_eq,mem_Iio]
  refine ⟨fun ⟨z,hz,h⟩ => out_positive_of_bit ha hz h,?_⟩
  intro h
  have he : volume {z | f (x,y,z) = true} ≠ 0 :=
    fun e => h ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr e)
  obtain ⟨z,hz,h'⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae (volume.ae_ne (1:I)))
  exact ⟨z,lt_of_le_of_ne (show z ≤ (1:I) from z.2.2) h',hz⟩

lemma lastL (ha : Alternating f) (x y : I) : (Tree.top f).L x y = true ↔ (x,y) ∈ hiL f :=
  lastR (flipOuter_alt ha) y x

lemma lastC (ha : Alternating f) (x y : I) : (Tree.top f).C x y = true ↔ (x,y) ∈ hiC f := by
  simp only [Tree.top,allOn,decide_eq_true_eq,mem_Iio]
  constructor
  · intro h
    change threshold f (x,y) = 1
    apply le_antisymm (show threshold f (x,y) ≤ (1:I) from (threshold f (x,y)).2.2)
    by_contra! h'
    obtain ⟨z,hz,hz'⟩ := exists_between h'
    exact hz.not_ge (threshold_of_bit ha (h z hz'))
  · intro h z hz
    exact bit_of_lt ha (hz.trans_eq (show threshold f (x,y) = 1 from h).symm)

lemma in_integral (hf : Measurable f) :
    (∫ p, Tree.incoming (event f) p) = M (event f) := by
  have he := event_meas hf
  have hh : Integrable ((event f).indicator (1 : T → ℝ)) volume := (integrable_const 1).indicator he
  rw [M,← integral_indicator_one he]
  conv_rhs => rw [Measure.volume_eq_prod,integral_prod_symm _ hh]
  apply integral_congr_ae
  filter_upwards with p
  have h : MeasurableSet {z | (z,p) ∈ event f} := he.preimage
    (measurable_id.prodMk measurable_const)
  rw [Tree.incoming,← integral_indicator_one h]
  rfl

lemma outer_R (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    outer τ (hiR f) (Tree.incoming (event f)) = τ - M (event f) + correction τ f := by
  let G := Tree.incoming (event f)
  let A := hiR f
  have hm := hiR_meas hf
  have hg : Integrable G volume := by
    refine Integrable.of_bound (incoming_meas (event_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards with p
    change ‖Tree.incoming (event f) p‖ ≤ 1
    rw [Real.norm_eq_abs,Tree.incoming,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hh : Integrable (fun p => one A p * G p) volume := by
    have he : (fun p => one A p * G p) = A.indicator G := by
      funext p; by_cases h : p ∈ A <;> simp [one,h]
    rw [he]
    exact hg.indicator hm
  let D := Aᶜ.indicator (fun p => G p - τ)
  have ih : Integrable D volume := (hg.sub (integrable_const τ)).indicator hm.compl
  have heq : outer τ A G = τ - M (event f) + ∫ p, D p := by
    have hi : (∫ p, τ - G p) = τ - M (event f) := by
      rw [integral_sub (integrable_const _) hg,integral_const,probReal_univ,one_smul,in_integral hf]
    erw [outer,← hi,← integral_const_mul,
      ← integral_sub ((one_int hm).const_mul τ) hh,
      ← integral_add ((integrable_const τ).sub hg) ih]
    apply integral_congr_ae
    filter_upwards with p
    change τ*one A p - one A p*G p = (τ-G p)+D p
    by_cases h : p ∈ A <;> simp [one,indicator,D,h]
  have hx := top_inverse hf ha hr
  rw [Measure.volume_eq_prod] at hx
  rw [heq, Measure.volume_eq_prod,integral_prod _ ih,correction]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with x hx
  let Z := {y | (outDeg f (x,y):ℝ) = 0}
  have hz : MeasurableSet Z := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
  have he : ∀ᵐ y, D (x,y) = Z.indicator (fun _ => 1-τ-inverseTrace f x) y := by
    filter_upwards [hx] with y hy
    by_cases h : y ∈ Z
    · have h' : (x,y) ∈ Aᶜ := fun e => e h
      unfold D
      rw [indicator_of_mem h,indicator_of_mem h']
      have he : G (x,y) = 1-inverseTrace f x := hy h
      rw [he,sub_right_comm]
    have h' : (x,y) ∉ Aᶜ := fun e => e h
    unfold D
    rw [indicator_of_notMem h,indicator_of_notMem h']
  rw [integral_congr_ae he,integral_indicator hz,setIntegral_const,smul_eq_mul]
  exact congrArg (· * (1-τ-inverseTrace f x)) (outBand_zero ha x)

lemma outer_L (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    outer τ (hiL f) (Tree.outgoing (event f)) =
      τ - M (event f) + correction τ (flipOuter f) := by
  have hh := outer_R (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_response hr)
  have he : M (event (flipOuter f)) = M (event f) :=
    (reverse_moments (event_meas hf)).2.1
  rw [he] at hh
  have hs (g : Pair → ℝ) : (∫ p : Pair, g p.swap) = ∫ p, g p :=
    integral_prod_swap (μ := (volume : Measure I)) (ν := volume) _
  rw [← hh,outer,outer,← hs (one (hiR (flipOuter f))),
    ← hs (fun p => one (hiR (flipOuter f)) p * Tree.incoming (event (flipOuter f)) p)]
  rfl

end Colouring.Continuum.Action
#print axioms Colouring.Continuum.Action.outer_L
