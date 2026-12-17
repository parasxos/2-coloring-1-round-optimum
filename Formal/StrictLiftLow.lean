module

public import StrictLiftTranspose

@[expose] public section


/-! W11–W18. Only the ordered adjacent comparison is needed for lower pairs. -/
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

open WeightedLayer (selected Pinned pairValue)
open Hessian (W W_false W_true)
variable (d:State f r)
include d
theorem State.lower :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) →
      1-(upperTrace (flipOuter f) p.1:ℝ)≤N f p.1 p.2 := by
  filter_upwards [ae_before (pair_bits d.meas),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd d.flip.nondegenerate)] with p hp ht hx
  rw [←ResetData.length]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hp,ht] with z hz hh he
  exact hz.2 (hh.mpr ⟨hx,he⟩)

theorem State.no_product
    (hc:∀ᵐ x:I,x<lowerCut (flipOuter f) → (upperTrace (flipOuter f) x:ℝ)≤1+(r:ℝ)-q f) :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<lowerCut f → Hessian.outer f p.1 p.2=0 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (Swap.before d.sign),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd d.lower),
    measurePreserving_fst.quasiMeasurePreserving.ae hc] with p hs he ht hx hy
  apply integral_eq_zero_of_ae
  filter_upwards [hs,measurePreserving_fst.quasiMeasurePreserving.ae he] with z hz h'
  by_cases hu:f (p.1,z)=true
  · have hn:f (z.1,z.2,p.2)≠true:=by
      intro hw
      have hh:N f p.1 z.1+D f z.1 z.2≤1-(r:ℝ):=hz.mp hu
      have hi:1-(p.2:ℝ)≤D f z.1 z.2:=outDeg_lower d.alt (hy.trans_le (lowerCut f).2.2) hw
      linarith only [hh,hi,h' hx,ht hx,show (p.2:ℝ)<q f from hy]
    rw [W_false hn,mul_zero];rfl
  change W f p.1 z.1 z.2*_=(0:ℝ)
  rw [W_false (show f (p.1,z.1,z.2)≠true from hu),zero_mul]

theorem State.low_bound
    (hc:∀ᵐ x:I,x<lowerCut (flipOuter f) → (upperTrace (flipOuter f) x:ℝ)≤1+(r:ℝ)-q f) :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<lowerCut f → pairValue f r p≤kernel f r p := by
  filter_upwards [d.no_product hc,center_fiber d.sign] with p hp hs hx hy
  rw [kernel,hp hx hy,sub_zero]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [hs] with z hz
  by_cases hi:f (p.1,z,p.2)=true
  · rw [W_true hi,one_mul]
    exact sub_nonneg.mpr (le_sub_iff_add_le'.mpr (hz.mp hi))
  rw [W_false hi,zero_mul];exact le_rfl

#print axioms State.no_product
#print axioms State.low_bound

end Colouring.Continuum.Residual.Arms.Lift
