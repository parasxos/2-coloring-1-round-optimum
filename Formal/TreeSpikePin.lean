module

public import TreeSpikeMargin

@[expose] public section


/-! A06. On a column with a spike, an increase of the outgoing degree
above the initial action would reach the excluded ordered pair. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

variable {f g : Rule} {e X s m x y r : I}

lemma bit_of_out_tail (ha : Alternating g) {x y w : I}
    (h : 1-D g x y < (w:ℝ)) : g (x,y,w) = true := by
  by_contra hb
  have he : {z | g (x,y,z) = true} ⊆ Ioi w := by
    intro z hz
    exact lt_of_not_ge fun hw => hb (Bool.le_iff_imp.mp (ha le_rfl le_rfl hw) hz)
  have hc : D g x y ≤ volume.real (Ioi w) := measureReal_mono he
  rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr w.2.2)] at hc
  linarith only [h,hc]

namespace Endpoint
variable (a : Endpoint f g e X s m)
include a

lemma spike_pin (hr : r < lowerCut (flipOuter g)) (h : SpikeExclusion g r) :
    ∀ᵐ y : I, y < r → ∀ᵐ z : I, lowerCut (flipOuter g) < z → z < lowerCut g →
      q g+0.008 < (upperTrace g z:ℝ) → D g y z ≤ 1-(upperTrace g z:ℝ) := by
  let c := a.term.sel
  have he : ∀ᵐ p : T, g p = true ↔ incident g p < 1 := c.response
  unfold SpikeExclusion at h
  rw [Measure.volume_eq_prod] at he h
  filter_upwards [Measure.ae_ae_of_ae_prod he,a.term_v_bound,
    spectator (flipOuter_meas c.meas) (flipOuter_alt c.alt) (flipOuter_minimal c.meas c.min)]
    with y hy hv hn l
  have hlt := l.trans hr
  rw [Measure.volume_eq_prod] at hy
  filter_upwards [Measure.ae_ae_of_ae_prod hy,Measure.ae_ae_of_ae_prod h] with z hz hz' ht hq hx
  by_contra! hD
  have hh : max (q g+0.008) (1-D g y z) < (upperTrace g z:ℝ) :=
    max_lt hx (by linarith only [hD])
  obtain ⟨w,hw,hw',hw₁,hw₂⟩ := regular_between
    (le_trans (show 0 ≤ q g+0.008 by linarith only [qpos c]) (le_max_left _ _))
    hh (upperTrace g z).2.2 (hz.and hz')
  obtain ⟨hwq,hwd⟩ := max_lt_iff.mp hw
  have hb := bit_of_out_tail c.alt hwd
  have hi : N g y z+(outDeg g (z,w):ℝ) < 1 := hw₁.mp hb
  have hn' : 1-(upperTrace (flipOuter g) y:ℝ) ≤ N g y z :=
    (hn hlt z ((show (0:I) < lowerCut (flipOuter g) from tpos c).trans ht)).2
  have hu : 0 < (outDeg g (z,w):ℝ) := lt_of_le_of_ne (outDeg _ _).2.1
    fun h => (show w < upperTrace g z from hw').not_ge (le_of_outDeg_zero c.alt h.symm)
  have hη := hw₂ ht hq hwq hu (by linarith only [hi,hn',hv hlt])
  have hy₀ : y < 1 := hlt.trans_le (lowerCut _).2.2
  linarith only [hη,inDeg_lower c.alt hy₀ hb,show (y:ℝ) < r from l]

lemma spike_test :
    ∀ᵐ x : I, x < lowerCut (flipOuter g) → ∀ᵐ z : I, z < lowerCut g →
      1 < (upperTrace (flipOuter g) x:ℝ)+upperTrace g z →
      lowerCut (flipOuter g) < z ∧ q g+0.008 < (upperTrace g z:ℝ) := by
  have hl := a.term.sel.lower_sign
  have hs := a.zero_square
  rw [Measure.volume_eq_prod] at hl hs
  have hu : 0.254 < u g := by rw [a.u_eq]; exact (a.active.proj.budgets a.active.sel).room
  rw [u] at hu
  filter_upwards [Measure.ae_ae_of_ae_prod hl,Measure.ae_ae_of_ae_prod hs,
    a.term_v_bound] with x hx hx' hv h
  filter_upwards [hx,hx',volume.ae_ne (lowerCut (flipOuter g))] with z hz hs' hn l hp
  refine ⟨lt_of_le_of_ne (le_of_not_gt fun he => ?_) hn.symm,?_⟩
  · exact ((hz h l).mpr (by rwa [add_comm])).ne' (hs' h he)
  linarith only [hu,hv h,hp]

#print axioms spike_pin
end Endpoint
end Colouring.Continuum
