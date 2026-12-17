module

public import TreeWeightedSubtract
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}


theorem upper_estimate (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hm:t f ≤ upperCut (flipOuter f)) :
    excess f r ≤ plateauLength (flipOuter f)*(max (plateauLength f-(t f-r)) 0*
      (upperCut (flipOuter f)-t f)-plateauLength f*(topLength f-(t f-r))+total (flipOuter f)) := by
  have hp := weighted_product hf ha hs
  have ht := tail_estimate (flipOuter_alt ha) hm r (plateauLength f)
    (sub_nonneg.mpr (plateauCut_box f).2)
  have he : 0 ≤ upperLoss r f :=
    integral_nonneg (fun _ => mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _))
  unfold excess
  change _ ≤ plateauLength (flipOuter f)*(max (plateauLength f-(q (flipOuter f)-r)) 0*
      (upperCut (flipOuter f)-q (flipOuter f))-plateauLength f*
      (topLength f-(q (flipOuter f)-r))+total (flipOuter f))
  linarith only [hp,ht,he]

theorem edge_tests (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (_hj:Stem f r) (hk:Stem (flipOuter f) r) (hn:volume {p|threshold f p=1}≠0)
    (hl:q f ≤ upperCut f) (hm:t f ≤ upperCut (flipOuter f)) (_hp:0≤excess f r)
    {P:ℝ} (hb:∀ᵐ x:I,lowerCut f<x → tailWidth f x ≤P) :
    (q f-r-topLength (flipOuter f))*(plateauCut f-q f) ≤ total f ∧
    (t f-r < plateauLength f → upperCut (flipOuter f)=plateauCut (flipOuter f)) ∧
    (t f-r < plateauLength f → q f-r < plateauLength (flipOuter f) → plateauLength f≤P) ∧
    excess f r ≤ plateauLength (flipOuter f)*(max (plateauLength f-(t f-r)) 0*
      (upperCut (flipOuter f)-t f)-plateauLength f*(topLength f-(t f-r))+total (flipOuter f)) :=
  ⟨upper_area hf ha hs hl,projection_equal (flipOuter_meas hf) (flipOuter_alt ha)
    hs.flip hk (flip_plateau_pos hn),fun _ => cap_projected hf ha hs hn hl hb,upper_estimate hf ha hs hm⟩

#print axioms upper_estimate
#print axioms edge_tests
end Colouring.Continuum.WeightedLayer
