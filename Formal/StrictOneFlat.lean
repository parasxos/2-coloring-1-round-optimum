module

public import StrictShellSingle
public import TreeSplitData
public import SharpStripLayer

@[expose] public section


/-! A11. The small trace is flat right through its own cut in the terminal representative. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


def P₁ (g : Rule) (x y : I) := ∫ ξ in Strip.band g, W g ξ x y

include a b
lemma end_cut : firstLow f = lowerCut (flipOuter g) := by
  rw [a.right]
  exact le_antisymm a.firstLow_flat.leR (le_sSup b)

lemma flat : FlatLow g (lowerCut (flipOuter g)) := by
  rw [← end_cut a b]
  exact a.firstLow_term

omit a in
lemma zero : area (flipOuter f)=0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [b.flat',width_trace b.flip.meas b.flip.alt b.flip.opt] with x hx hw hs
  rw [hw hs,hx hs,q,sub_self];rfl

lemma low_vanish : ∀ᵐ v:T, lowerCut (flipOuter g) < v.2.1 →
    v.2.2 < lowerCut (flipOuter g) → g v ≠ true := by
  have he := (Base.initial a).low_first a
  rw [end_cut a b] at he
  exact he


omit b in
lemma P₁_bound : ∀ᵐ x:I, ∀ y:I, y<1 → P₁ g x y ≤ exc g x := by
  filter_upwards [ae_rev (Terminal.graph_null (upperTrace_mono a.flat.alt).measurable)] with x he y hy
  let S := {z | z < lowerCut g ∧ x < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.flat.alt).measurable.subtype_val)
  change _ ≤ volume.real S
  rw [← integral_indicator_one hm]
  apply le_trans _ (setIntegral_le_integral (s:=Strip.band g)
    ((integrable_const 1).indicator hm) (Eventually.of_forall fun _ => (ind_box _ _).1))
  refine setIntegral_mono_on_ae ((Collapse.bbits a.flat.meas).comp
    (measurable_id.prodMk measurable_const)).int.integrableOn
    ((integrable_const 1).indicator hm).integrableOn measurableSet_Ioo ?_
  filter_upwards [he] with z hz h
  by_cases hg : g (z,x,y)=true
  · have ht : x ≤ upperTrace g z :=
      (threshold_of_bit a.flat.alt hg).trans (threshold_le_upperTrace _ _ hy)
    rw [indicator_of_mem (show z∈S from ⟨h.2,lt_of_le_of_ne ht hz⟩)]
    exact (bits_bounds g _).2
  rw [show W g z x y = 0 from W_false hg]
  exact (ind_box _ _).1

lemma exc_band (hx : lowerCut g<x) :
    exc g x = volume.real {z | z∈Strip.band g ∧ x<upperTrace g z} := by
  apply measureReal_congr
  filter_upwards [(flat a b).flat,volume.ae_ne (lowerCut (flipOuter g))] with z hz hn
  refine ⟨fun h => ⟨⟨lt_of_le_of_ne (le_of_not_gt fun h' => ?_) hn.symm,h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩
  exact hx.not_ge (h.2.le.trans_eq (hz h'))

lemma exc_bound (hx : lowerCut g<x) : exc g x ≤ q g-t g := by
  rw [exc_band a b hx,← band_mass a.term.sel]
  exact measureReal_mono (fun _ hz => hz.1)

lemma P₁_exact : ∀ᵐ v:Pair, lowerCut g<v.1 → edge g<v.2 → P₁ g v.1 v.2 = exc g v.1 := by
  filter_upwards [ae_before (Split.exterior (flat a b) le_rfl)] with v he hx hy
  let S := {z | z∈Strip.band g ∧ v.1 < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.flat.alt).measurable.subtype_val)
  rw [exc_band a b hx,← integral_indicator_one hm,P₁,← integral_indicator measurableSet_Ioo]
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

#print axioms P₁_exact
#print axioms P₁_bound

end Colouring.Continuum.OneFlat
