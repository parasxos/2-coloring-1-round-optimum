module

public import StrictStripeCharge
public import GapFinal
public import SharpKernelSquare

@[expose] public section


/-! A04. In the small-gap case, reverse the exterior ranks before
the marked trial. Thus the active width is the shorter side's V.
No simultaneous onset of the two widths is assumed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Hessian ZPlateau Child

namespace Stripe
variable {f : Rule} {s : I}

lemma loss_flip (hf : Measurable f) (q : I) (k : ℝ) :
    highLoss (flipOuter f) q k = highLoss f q k := by
  have hm : MeasurableSet (Removal.retained (event f) q) :=
    (event_meas hf).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have he : Removal.retained (event (flipOuter f)) q =
      Tree.reverse (Removal.retained (event f) q) := by
    ext x
    simp only [Removal.retained,Tree.reverse,Tree.rev₃,mem_preimage,mem_inter_iff,mem_prod,
      event,mem_ofPred_eq,flipOuter]
    tauto
  obtain ⟨_,m,j⟩ := Tree.reverse_moments hm
  simp only [highLoss,he,m,j]

lemma zero_if_idle (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hi : ∀ᵐ p : Pair, p.1<lowerCut f → lowerCut f<p.2 → D f p.1 p.2 = 0) :
    area f=0 := by
  rw [Measure.volume_eq_prod] at hi
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [Measure.ae_ae_of_ae_prod hi,width_trace hf ha h,
    volume.ae_ne (0:I)] with b hb hw hn l
  have eh : upperTrace f b = lowerCut f := by
    refine le_antisymm (le_of_not_gt fun h' => ?_) (lowerCut_le_upperTrace _
      (lt_of_le_of_ne b.2.1 hn.symm))
    obtain ⟨y,hy,hy',he⟩ := regular_between (lowerCut f).2.1
      (show (lowerCut f:ℝ) < upperTrace f b from h') (upperTrace f b).2.2 hb
    exact (show y < upperTrace f b from hy').not_ge (le_of_outDeg_zero ha (he l hy))
  rw [hw l,eh,q,sub_self]
  rfl

lemma clean (a : FlatLow f s)
    (hi : ∀ᵐ p:T, p.2.2 < s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1))
    (h : lowerCut f ≤ lowerCut (flipOuter f)) (hz : Square f (lowerCut f))
    (hw : 0.365 < q f) (hq : t f<0.375) (hd : t f-q f ≤ 0.003)
    (he : area (flipOuter f)<0.0013)
    (hloss : highLoss f (lowerCut (flipOuter f)) (1-2*t f) ≤ 0.0000078) : area f=0 := by
  have ht : q f ≤ t f := h
  have hh : 2*q f ≤ 1 := by linarith
  have H : q f*t f*(t f-q f)+(1-q f)*area (flipOuter f) ≤ 0.00125 := by
    have q₀ : 0 ≤ q f := (lowerCut f).2.1
    have t₀ : 0 ≤ t f := (lowerCut (flipOuter f)).2.1
    have hu := mul_le_mul (mul_le_mul (ht.trans hq.le) hq.le t₀ (by norm_num)) hd
      (sub_nonneg.mpr ht) (by norm_num)
    have hv := mul_le_mul (show 1-q f≤0.635 by linarith only [hw]) he.le
      (area_nonneg a.flip.meas a.flip.alt a.flip.opt) (by norm_num)
    linarith only [hu,hv]
  apply zero_if_idle a.meas a.alt a.opt
  filter_upwards [pair_price a.meas a.alt a.opt hz,peak a.meas a.alt a.opt hh,
    measurePreserving_snd.quasiMeasurePreserving.ae (cost_bound a hi h hz)] with p hp hv hc l r
  refine le_antisymm (le_of_not_gt fun hy => ?_) measureReal_nonneg
  exact inactive a.meas a.alt hw h hq a.cap' hd hloss ((hc r).trans H)
    (hp l r.le hy).1 (hv l r) (hp l r.le hy).2.1

end Stripe

namespace Endpoint
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem spike_gap_lower (hB : 0 < area (flipOuter f)) : 0.003 < q f-t f := by
  by_contra! hd
  obtain ⟨ht,hq,he,hl⟩ := a.small_term hd
  have h₀ : area g < 0.0013 :=
    (le_add_of_nonneg_right (area_nonneg a.flat.flip.meas a.flat.flip.alt a.flat.flip.opt)).trans_lt he
  have h₁ : q g - t g ≤ 0.003 := by rw [a.q_eq,a.t_eq];exact hd
  have h₂ : Stripe.Square (flipOuter g) (lowerCut (flipOuter g)) :=
    Stripe.square_flip a.zero_square
  have h₃ : highLoss (flipOuter g) (lowerCut g) (1-2*q g) ≤ 0.0000078 := by
    rw [Stripe.loss_flip a.flat.meas]
    exact hl
  have hz := Stripe.clean a.flat.flip (reverse_outer.quasiMeasurePreserving.ae a.init.bitL)
    a.term.sel.orient h₂ ht hq h₁ h₀ h₃
  rw [a.area_right] at hz
  exact hB.ne' hz

#print axioms spike_gap_lower
end Endpoint
end Colouring.Continuum
