module

public import SharpStripData
public import StrictStripeCost
public import Peaks

@[expose] public section


/-! A07. A high first input and an intermediate centre have strictly
positive gain at every high last input, up to the null response set. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

lemma free_price (a : Selected g) :
    ∀ᵐ z:Pair, z.2<z.1 → N g z.1 z.2 ≤ max (1-(z.1:ℝ)) (z.2:ℝ) := by
  have mp : MeasurePreserving (Prod.swap : Pair × I → T) volume volume := Measure.measurePreserving_swap
  have hh := mp.quasiMeasurePreserving.ae a.response
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with z hz h
  have hs : {x | g (x,z.1,z.2)=true} ≤ᵐ[volume] Ioi (min z.1 (σ z.2)) := by
    filter_upwards [hz] with x hx h'
    by_contra! he
    have hu := le_min_iff.mp (show x ≤ min z.1 (σ z.2) from le_of_not_gt he)
    have hl := peak_cost a.alt hu.1 h.le h'
    have hr : incident g (x,z.1,z.2) < 1 := hx.mp h'
    linarith only [hl,hr,show (x:ℝ) ≤ 1-(z.2:ℝ) from hu.2]
  have hh := len_ae hs
  rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min _ _ : I).2.2)] at hh
  refine hh.trans_eq ?_
  change 1-min (z.1:ℝ) (1-(z.2:ℝ)) = _
  rcases le_total (z.1:ℝ) (1-(z.2:ℝ)) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith only [h] : (z.2:ℝ) ≤ 1-(z.1:ℝ))]
  rw [min_eq_right h,sub_sub_cancel,max_eq_right (by linarith only [h] : 1-(z.1:ℝ) ≤ (z.2:ℝ))]

theorem high_fill (a : Endpoint f g e X s m) :
    ∀ᵐ z:T, 1-q g < (z.1:ℝ) → z.2.1 < lowerCut g → lowerCut g < z.2.2 → g z = true := by
  have c := a.term.sel
  have hq : q g < 0.476 := a.q_eq.trans_lt a.trim.2.1
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [mp.quasiMeasurePreserving.ae (free_price c),c.response,
    measurePreserving_snd.quasiMeasurePreserving.ae (Stripe.peak c.meas c.alt c.min
      (s:=lowerCut g) (show 2*q g ≤ 1 by linarith only [hq]))] with z hn hr hu hx hy hz
  have he : N g z.1 z.2.1 < q g :=
    (hn (show z.2.1 < z.1 from hy.trans (show q g < (z.1:ℝ) by linarith only [hq,hx]))).trans_lt
      (max_lt (by linarith only [hx]) (show (z.2.1:ℝ)<q g from hy))
  have hd : D g z.2.1 z.2.2 ≤ 1-q g := hu hy hz
  apply hr.mpr
  change N g z.1 z.2.1 + D g z.2.1 z.2.2 < 1
  linarith only [he,hd]

namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

theorem high_out :
    ∀ᵐ z:T, 1-q g < (z.1:ℝ) → lowerCut (flipOuter g) < z.2.1 → z.2.1 < lowerCut g →
      lowerCut g < z.2.2 → h z = true := by
  filter_upwards [high_fill a,b.idle] with z hz hi hx _ hy hw
  rw [hi (Or.inl (fun h => hy.not_ge h.2.1.le))]
  exact hz hx hy hw

theorem high_cap :
    ∀ᵐ z:Pair, 1-q g < (z.1:ℝ) → lowerCut (flipOuter g) < z.2 → z.2 < lowerCut g →
      1-q g ≤ D h z.1 z.2 := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae (b.high_out a)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz hx hy hw
  have hi : Ioi (lowerCut g) ≤ᵐ[volume] {x | h (z.1,z.2,x) = true} := by
    filter_upwards [hz] with x hx' hu
    exact hx' hx hy hw hu
  have hh := len_ae hi
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2)] at hh

#print axioms high_cap
end Prefix
end Colouring.Continuum.Strip
