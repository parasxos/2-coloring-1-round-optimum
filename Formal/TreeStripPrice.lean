module

public import StrictResetCap

@[expose] public section


/-! A09. On a new layer the incoming price at every residual centre
is independent of the last label. This uses the saturation of the
unchanged low ranks in the original rule. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Layer
variable (c : Layer f g h l β) (b : Prefix f g h l p) (a : Endpoint f g e X s m)

lemma order (a : Endpoint f g e X s m) : lowerCut (flipOuter g) < lowerCut g := by
  rw [a.right,a.left]
  exact a.active.proj.less

lemma less_cut (a : Endpoint f g e X s m) : t g+vm f < q g := by
  rw [a.t_eq,a.q_eq]
  linarith only [a.active.proj.less,a.vm_cap.trans_le (min_le_right _ _)]

include c a

lemma gap : lowerCut g < σ β := by
  have he : (β:ℝ) ≤ lowerCut (flipOuter g) := c.low.le.trans a.firstLow_term.leR
  change (lowerCut g:ℝ) < 1-(β:ℝ)
  linarith only [a.firstLow_term.gap,he]

include b

theorem price :
    ∀ᵐ r : I×I, r.1 ∈ Ioo (lowerCut g) (σ l) → r.2 ∈ Ioo (σ β) (σ l) →
      N h r.1 r.2 = volume.real {z : I | lowerCut g < z ∨ r.1 < upperTrace g z} := by
  have hs := zero_saturates a.flat.meas a.flat.alt a.flat.opt
  rw [Measure.volume_eq_prod] at hs
  have hh := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hs)
  have hq := (show MeasurePreserving (Prod.swap : (I×I)×I → T) volume volume from
    Measure.measurePreserving_swap).quasiMeasurePreserving.ae (c.cube.and (b.cube.and b.idle))
  rw [Measure.volume_eq_prod] at hq
  have hw : Measurable (fun r : I×I => upperTrace g r.2) :=
    (upperTrace_mono a.flat.alt).measurable.comp measurable_snd
  filter_upwards [Measure.ae_ae_of_ae_prod hq,measurePreserving_snd.quasiMeasurePreserving.ae hh,
    free_graph hw] with r hr hs' hn hx hi
  apply measureReal_congr
  filter_upwards [hr,hs',hn,volume.ae_ne (lowerCut g),volume.ae_ne (σ l)]
    with z hz hs'' hn' hzq hzl
  rcases lt_or_gt_of_ne hzq with hl|hu
  · have he := hz.2.2 (Or.inl (show fixed (lowerCut g) l z r.1 r.2 from
      fun ht => hl.not_ge ht.1.le))
    change h (z,r.1,r.2) = g (z,r.1,r.2) at he
    have hh' : σ r.2 < firstLow f := (unitInterval.symm_lt_comm.mp hi.1).trans c.low
    have hk : threshold g (z,r.2) = upperTrace g z := by
      simpa using hs'' (a.firstLow_term.low_zero hh' hl)
    rw [he,or_iff_right hl.not_gt]
    exact ⟨fun hb => lt_of_le_of_ne ((threshold_of_bit a.flat.alt hb).trans_eq hk) hn',
      fun hm => bit_of_lt a.flat.alt (hm.trans_eq hk.symm)⟩
  apply iff_of_true _ (.inl hu)
  rcases lt_or_gt_of_ne hzl with hz'|hz'
  · exact hz.1 ⟨hu,hz'⟩ hx hi
  by_contra hb
  exact hx.2.not_ge ((hz.2.1 hu hx.1 ((c.gap a).trans hi.1) (.inl hz')).mp hb).1.le

theorem price_lower :
    ∀ᵐ r : I×I, r.1 ∈ Ioo (lowerCut g) (σ l) → r.2 ∈ Ioo (σ β) (σ l) →
      1-q g ≤ N h r.1 r.2 := by
  filter_upwards [c.price b a] with r hr hx hi
  rw [hr hx hi]
  have hq : volume.real (Ioi (lowerCut g)) = 1-q g := by
    rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal
      (sub_nonneg.mpr (lowerCut g).2.2)]
    rfl
  rw [← hq]
  exact measureReal_mono (fun _ hz => Or.inl hz)

#print axioms price_lower
end Layer
end Colouring.Continuum.Strip
