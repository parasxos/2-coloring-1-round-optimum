module

public import StrictLiftBottom

@[expose] public section


/-! W11–W18. The positive gain beyond the unweighted trial on a low ordered pair. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def gift (f:Rule) (r x:I) := ∫ z in Iio (lowerCut f),
  max (WeightedLayer.rise (flipOuter f) x+WeightedLayer.rise f z-(1+(r:ℝ)-q f-t f)) 0

def short (f:Rule) (r:I) := {x:I|x<lowerCut (flipOuter f) ∧ (x:ℝ)<(r:ℝ)+
  WeightedLayer.plateauLength (flipOuter f)}

lemma short_meas (f:Rule) (r:I) : MeasurableSet (short f r) :=
  measurableSet_Iio.inter (measurableSet_lt measurable_subtype_coe measurable_const)

lemma rise_bd (ha:Alternating f) : Bounded (WeightedLayer.rise f) :=
  (Bounded.unit ((upperTrace_mono ha).measurable.subtype_val) fun x=>(upperTrace f x).2).sub
    (Bounded.const _)

lemma gift_bd (ha:Alternating f) (r:I) : Bounded (gift f r) := by
  let G:=fun p:Pair=>max (WeightedLayer.rise (flipOuter f) p.1+WeightedLayer.rise f p.2-
    (1+(r:ℝ)-q f-t f)) 0
  have he:Bounded G := by
    have hu:=(((rise_bd (flipOuter_alt ha)).comp (measurable_fst (β:=I))).add
      ((rise_bd ha).comp measurable_snd)).sub (Bounded.const (1+(r:ℝ)-q f-t f))
    obtain ⟨C,hC⟩:=hu.bound
    refine ⟨hu.meas.max measurable_const,max C 0,?_⟩
    intro x
    unfold G
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le_max ((le_abs_self _).trans (hC x)) le_rfl
  have h₀ : gift f r=fun x=>∫ y,(Prod.snd ⁻¹' Iio (lowerCut f)).indicator G (x,y) := by
    funext x
    rw [gift,←integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun y=>by
      by_cases h:y<lowerCut f <;> simp [G,indicator,h])
  rw [h₀]
  exact (he.indicator (measurableSet_Iio.preimage measurable_snd)).row

#print axioms gift_bd

end Colouring.Continuum.Residual.Arms.Lift
