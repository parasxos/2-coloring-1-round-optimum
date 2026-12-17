module

public import StrictMatchReach

@[expose] public section


/-! K05. Layer cake for all weighted cuts, including the saturated upper interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open OneFlat (P₁)
open Hessian (W W_false W_true)
variable (a:Source g r)
include a
lemma P₁_bound : ∀ᵐ x:I, ∀ y:I, y<1 → P₁ g x y ≤ exc g x := by
  filter_upwards [ae_rev (Terminal.graph_null (upperTrace_mono a.pins.state.alt).measurable)] with x he y hy
  let S := {z | z < lowerCut g ∧ x < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.pins.state.alt).measurable.subtype_val)
  change _ ≤ volume.real S
  rw [← integral_indicator_one hm]
  apply le_trans _ (setIntegral_le_integral (s:=Strip.band g)
    ((integrable_const 1).indicator hm) (Eventually.of_forall fun _ => (ind_box _ _).1))
  refine setIntegral_mono_on_ae ((Collapse.bbits a.pins.state.meas).comp
    (measurable_id.prodMk measurable_const)).int.integrableOn
    ((integrable_const 1).indicator hm).integrableOn measurableSet_Ioo ?_
  filter_upwards [he] with z hz h
  by_cases hg : g (z,x,y)=true
  · have ht : x ≤ upperTrace g z :=
      (threshold_of_bit a.pins.state.alt hg).trans (threshold_le_upperTrace _ _ hy)
    rw [indicator_of_mem (show z∈S from ⟨h.2,lt_of_le_of_ne ht hz⟩)]
    exact (bits_bounds g _).2
  rw [show W g z x y = 0 from W_false hg]
  exact (ind_box _ _).1

lemma exc_band (hx : lowerCut g<x) :
    exc g x = volume.real {z | z∈Strip.band g ∧ x<upperTrace g z} := by
  apply measureReal_congr
  filter_upwards [(a.pins.flat.mono fun _ h h' => (h h').1),volume.ae_ne (lowerCut (flipOuter g))] with z hz hn
  refine ⟨fun h => ⟨⟨lt_of_le_of_ne (le_of_not_gt fun h' => ?_) hn.symm,h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩
  exact hx.not_ge (h.2.le.trans_eq (hz h'))

lemma exc_bound (hx : lowerCut g<x) : exc g x ≤ q g-t g := by
  rw [exc_band a hx,← a.mass]
  exact measureReal_mono (fun _ hz => hz.1)

lemma P₁_exact : ∀ᵐ v:Pair, lowerCut g<v.1 → cEdge g r<v.2 → P₁ g v.1 v.2 = exc g v.1 := by
  filter_upwards [ae_before (a.exterior)] with v he hx hy
  let S := {z | z∈Strip.band g ∧ v.1 < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.pins.state.alt).measurable.subtype_val)
  rw [exc_band a hx,← integral_indicator_one hm,P₁,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases h : z∈Strip.band g
  · rw [indicator_of_mem h]
    by_cases h' : v.1<upperTrace g z
    · rw [indicator_of_mem (show z∈S from ⟨h,h'⟩)]
      exact W_true ((hz h.2 hy).mpr h')
    rw [indicator_of_notMem (show z∉S from fun he => h' he.2)]
    exact W_false fun hb => h' ((hz h.2 hy).mp hb)
  rw [indicator_of_notMem h,indicator_of_notMem (show z∉S from fun he => h he.1)]


lemma price_mass (hw:cEdge g r≤w) :
    (∫ y in Ioo (lowerCut g) w, exc g y) = WeightedLayer.total g := by
  let S := {p : I × I | p.1 < upperTrace g p.2}
  have ms : MeasurableSet S := measurableSet_lt measurable_fst
    ((upperTrace_mono a.pins.state.alt).measurable.comp measurable_snd)
  let G := S.indicator (1:I × I → ℝ)
  let R := Ioo (lowerCut g) w
  let L := Iio (lowerCut g)
  have ig : Integrable G ((volume.restrict R).prod (volume.restrict L)) :=
    (integrable_const 1).indicator ms
  have e (x : I) : exc g x = ∫ y in L, G (x,y) := by
    let V := {y | x < upperTrace g y}
    have mv : MeasurableSet V := measurableSet_lt measurable_const (upperTrace_mono a.pins.state.alt).measurable
    change volume.real (L ∩ V) = ∫ y in L, V.indicator (1:I → ℝ) y
    rw [integral_indicator_one mv,measureReal_def,measureReal_def,Measure.restrict_apply mv,inter_comm]
  simp_rw [e]
  rw [integral_integral_swap (f:=fun x y => G (x,y)) ig]
  apply integral_congr_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
  filter_upwards [volume.ae_ne (0:I)] with y hy h'
  change (∫ x in R, (Iio (upperTrace g y)).indicator (1:I → ℝ) x) =
    (upperTrace g y:ℝ)-q g
  have eq : Iio (upperTrace g y) ∩ R = Ioo (lowerCut g) (upperTrace g y) := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le ((a.bound h').le.trans hw)⟩⟩
  rw [integral_indicator_one measurableSet_Iio,measureReal_def,Measure.restrict_apply measurableSet_Iio,
    eq,←measureReal_def,massIoo (lowerCut_le_upperTrace g (lt_of_le_of_ne y.2.1 hy.symm))]
  rfl

#print axioms price_mass
#print axioms P₁_exact

end Colouring.Continuum.Residual.Arms.Step
