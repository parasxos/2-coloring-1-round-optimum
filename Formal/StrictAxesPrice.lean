module

public import TreeWeightedPairData
public import TreeWeightedGeometry

@[expose] public section


/-! W11. The high trial attains at least the opposite inverse area at every regular upper pair. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip ResetData
open Hessian (N D W)
variable {f : Rule} {r i j x y : I}


def endpoint (f:Rule) (r:I) := (q f-r)*(1-q f)-total f

lemma null_cut (ha:Alternating f) (hn:∀ᵐ p:I×I,threshold f p≠1) : plateauCut f=1 := by
  refine le_antisymm (plateauCut_box f).2 (le_of_not_gt fun h => ?_)
  obtain ⟨x,hx,_,he⟩ := regular_between (plateauCut_box _).1 h le_rfl (ae_fwd hn)
  obtain ⟨y,hy,hu⟩ := plateau_after_cut ha (x:=x) hx
  obtain ⟨z,hz,hv⟩ := high_hit hy he
  exact hv (le_antisymm (threshold f (x,z)).2.2 (hu.symm.trans_le
    (threshold_mono ha (show (x,y)≤(x,z) from ⟨le_rfl,hz.1.le⟩))))

lemma null_trace (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) (hn:∀ᵐ p:I×I,threshold f p≠1) :
    ∀ᵐ x:I,lowerCut f<x → upperTrace f x=1 := by
  filter_upwards [trace_floor hf ha hs hj] with x he hx
  exact le_antisymm (upperTrace f x).2.2
    ((null_cut ha hn).symm.trans_le (he hx))

lemma null_axis (ha:Alternating f) (hm:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1) (r:I) :
    (∫ x in Ioi (lowerCut f),inverseTrace f x-(r:ℝ))=endpoint f r := by
  rw [integral_sub (inverse_integrable f).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,length,full_layer ha le_rfl hm,Ioo_self,Measure.restrict_empty,
    integral_zero_measure]
  unfold endpoint q
  ring

lemma null_lower (hf:Measurable f) (ha:Alternating f)
    (hm:∀ᵐ x:I,lowerCut (flipOuter f)<x → upperTrace (flipOuter f) x=1) (hj:j<1) (r:I) :
    endpoint (flipOuter f) r ≤ (1-(r:ℝ))*(1-t f) -
      (∫ y in Ioi (lowerCut (flipOuter f)),(outDeg f (j,y):ℝ)) := by
  have he : (∫ y in Ioi (lowerCut (flipOuter f)),D f j y)≤
      (∫ y in Ioi (lowerCut (flipOuter f)),1-inverseTrace (flipOuter f) y) := by
    refine setIntegral_mono_on_ae (d_int hf _).integrableOn
      ((integrable_const _).sub (inverse_integrable _)).integrableOn measurableSet_Ioi ?_
    filter_upwards [inverseD_ae (flipOuter_alt ha)] with y hy _
    exact (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) y hj).trans_eq (congrArg (1-·) hy)
  rw [integral_sub (integrable_const _) (inverse_integrable _).integrableOn,setIntegral_const,
    smul_eq_mul,length] at he
  rw [←null_axis (flipOuter_alt ha) hm r,integral_sub (inverse_integrable _).integrableOn
    (integrable_const _),setIntegral_const,smul_eq_mul,length]
  change _ ≤ (1-(r:ℝ))*(1-(lowerCut (flipOuter f):ℝ)) - (∫ y in Ioi (lowerCut (flipOuter f)),D f j y)
  linarith only [he]

#print axioms null_lower
#print axioms null_trace

end Colouring.Continuum.WeightedLayer
