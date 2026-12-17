module

public import StrictLiftGift

@[expose] public section


/-! W11–W18. Exact ordered adjacent cost against an initial endpoint. -/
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
theorem State.income :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<r →
      let k:=1-(r:ℝ)
      let n:=1-t f-WeightedLayer.rise (flipOuter f) p.1
      pairValue f r p=k*n+(k-n)*(1-q f)+gift f r p.1 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I)),d.in_price,measurePreserving_fst.quasiMeasurePreserving.ae d.flip.row_value,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd d.rows),ae_after d.sign]
    with p hu hi hn hd hs hx hy k n
  obtain ⟨he,hz⟩:=hi hy
  have he':(inDeg f p:ℝ)=n:=he.trans (hn hx)
  let H:=fun z=>W f p.1 p.2 z
  let G:=fun z=>D f p.2 z
  have hH:Bounded H:=(Collapse.bbits d.meas).comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))
  have hG:Bounded G:=(Hessian.D_bd d.meas).comp (measurable_const.prodMk measurable_id)
  have hc : 0≤k-n := by
    unfold k n
    linarith only [WeightedLayer.rise_pos (flipOuter f)
      (lt_of_le_of_ne p.1.2.1 hu.symm),show (r:ℝ)<t f from d.right]
  have hw : (∫ z,H z*(k-n-G z))=gift f r p.1+(1-q f)*(k-n) := by
    rw [WeightedLayer.split_cut (hH.mul ((Bounded.const _).sub hG)).int (lowerCut f)]
    congr 1
    · refine setIntegral_congr_ae measurableSet_Iio ?_
      filter_upwards [hs,hd,d.row_value] with z hS hD hR h
      have hh:f (p.1,p.2,z)=true ↔ n+G z≤k := by
        change f (p.1,p.2,z)=true ↔ n+(outDeg f (p.2,z):ℝ)≤k
        rw [←he']; exact hS
      have hj:G z=1-q f-WeightedLayer.rise f z:=(hD hy).trans (hR h)
      have ht:k-n-G z=WeightedLayer.rise (flipOuter f) p.1+WeightedLayer.rise f z-
          (1+(r:ℝ)-q f-t f) := by rw [hj];unfold k n;ring
      rw [←ht]
      by_cases hw:n+G z≤k
      · rw [show H z=1 from W_true (hh.mpr hw),one_mul,max_eq_left (by linarith only [hw])]
      rw [show H z=0 from W_false (mt hh.mp hw),zero_mul,max_eq_right (by linarith only [hw])]
    rw [show q f=(lowerCut f:ℝ) from rfl,←ResetData.length,←smul_eq_mul,←setIntegral_const]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hs,hd] with z hS hD h
    have hz:G z=0:=(hD hy).trans (WeightedLayer.inactive d.alt h)
    have hh:f (p.1,p.2,z)=true ↔ n+G z≤k:=by
      change f (p.1,p.2,z)=true ↔ n+(outDeg f (p.2,z):ℝ)≤k
      rw [←he']; exact hS
    rw [show H z=1 from W_true (hh.mpr (by linarith only [hc,hz])),hz,sub_zero,one_mul]
  simp only [mul_sub _ (k-n)] at hw
  erw [integral_sub (hH.int.mul_const _) (hH.mul hG).int,integral_mul_const,
    show (∫ z,H z)=(outDeg f p:ℝ) from Collapse.int_out d.meas p] at hw
  change (∫ x,bits f (x,p)*(inDeg f (x,p.1):ℝ))=0 at hz
  rw [pairValue,he',hz]
  change k*_-_-_- (∫ z,H z*G z)=_
  linarith only [hw]

#print axioms State.income

end Colouring.Continuum.Residual.Arms.Lift
