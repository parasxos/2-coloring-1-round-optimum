module

public import TreeSpikeTriangle
public import TreeSpikeFinal

@[expose] public section


/-! A09. A triangular continuation in the reset rule gives the forbidden
ordered comparison in the original monotone representative. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

variable {f g h : Rule} {e X s m x y r w : I}

namespace SpikeReset
variable (b : SpikeReset f g h)
include b

theorem sections :
    ∀ᵐ p : I×I, lowerCut (flipOuter g) < p.1 → p.1 < lowerCut g →
      lowerCut g < p.2 → (∀ᵐ z, h (p.1,p.2,z) = g (p.1,p.2,z)) ∧
        inDeg h p = inDeg g p ∧ outDeg h p = outDeg g p := by
  have he := (show MeasurePreserving
    (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume from
      volume_preserving_prodAssoc).quasiMeasurePreserving.ae b.out
  have hi := (show MeasurePreserving (Prod.swap : (I×I)×I → I×(I×I)) volume volume from
    Measure.measurePreserving_swap).quasiMeasurePreserving.ae b.inc
  rw [Measure.volume_eq_prod] at he hi
  filter_upwards [Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hi] with p hp hi' hx hx' hy
  have ho : ∀ᵐ z, h (p.1,p.2,z) = g (p.1,p.2,z) := hp.mono fun _ he => he hx hx' hy
  refine ⟨ho,Subtype.ext (measureReal_congr ?_),Subtype.ext (measureReal_congr ?_)⟩
  · filter_upwards [hi'] with z hz
    exact iff_of_eq (congrArg (· = true) (hz hx hx' hy))
  filter_upwards [ho] with z hz
  exact iff_of_eq (congrArg (· = true) hz)

theorem upper (a : Endpoint f g e X s m) :
    ∀ᵐ p : I×I, p.1 < lowerCut g → Hessian.charge h p.1 p.2 ≤
      (1-(inDeg h p:ℝ))*((outDeg h p:ℝ)-(firstLow f:ℝ)) := by
  have ho : Optimal (2-2*(1:ℝ)) h := by norm_num; exact b.opt
  have mp : MeasurePreserving (fun p : I×I×I => (p.2.2,p.2.1,p.1)) volume volume :=
    reverse_outer
  have he := mp.quasiMeasurePreserving.ae b.low
  rw [Measure.volume_eq_prod] at he
  filter_upwards [incoming_of_ordered b.meas ho,measurePreserving_fst.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod he)] with p hp hh l
  apply incoming_charge b.meas hp
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh,volume.ae_ne (0:I)] with i hi hn
  have hh' : (0:I) < i := lt_of_le_of_ne i.2.1 hn.symm
  apply omitted_cost hh'
  filter_upwards [hi] with z hz hm
  intro hc
  have ht : g (z,i,p.1) = true := (hz hm l).symm.trans hc
  exact hh'.not_ge ((threshold_of_bit a.term.sel.alt ht).trans_eq
    (a.firstLow_term.low_zero hm l))

end SpikeReset

namespace Endpoint
variable (a : Endpoint f g e X s m)
include a

theorem triangle_floor (b : SpikeReset f g h) (hT : SpikeTriangle g h (spikeTarget f)) :
    SpikeFloor f g := by
  let R : I := ⟨spikeTarget f,le_min (firstLow f).2.1 (mul_nonneg (by norm_num)
    (tpos a.active.sel).le),(min_le_left _ _).trans (firstLow f).2.2⟩
  have hh := SpikeTriangle.lower (r:=R) hT
  filter_upwards [b.sections,b.upper a,measurePreserving_snd.quasiMeasurePreserving.ae hh]
    with p hp hu hm ht hx hw hy hy'
  have hw' : lowerCut g < p.2 := (show q g < (p.2:ℝ) from by linarith only [hw])
  obtain ⟨he,hi,ho⟩ := hp ht hx hw'
  have hq : lowerCut g ≤ σ (outDeg g p) := by
    change q g ≤ 1-(outDeg g p:ℝ)
    have h' : 0.254 < u g := by rw [a.u_eq]; exact (a.active.proj.budgets a.active.sel).room
    rw [u] at h'
    linarith only [h',hy']
  have hl : R ≤ outDeg g p := (min_le_left _ _).trans hy
  have hv := hu hx
  rw [hi,ho] at hv
  exact (triangle_charge b.meas a.term.sel.alt hl hq he (hm hw)).trans hv

theorem triangle_impossible (hB : 0 < area (flipOuter f)) (b : SpikeReset f g h)
    (hT : SpikeTriangle g h (spikeTarget f)) : False :=
  a.spike_impossible hB (a.triangle_floor b hT)

#print axioms triangle_impossible
end Endpoint
end Colouring.Continuum
