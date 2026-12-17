module

public import StrictReachPrice

@[expose] public section


/-! W13. Every active outgoing interval from the low side exceeds the projection depth. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
open Hessian (N D W)
open Collapse (Bounded)
variable {f : Rule} {r i j x y : I} {ρ π d : ℝ}


lemma reach_scalar {q r τ B η Y:ℝ}
    (hr:0<r) (hq:r<q) (hp:r≤η) (hπ:0≤π) (hY:0<Y)
    (hd:d<q-r) (he:(q-r)*d<q*τ+π)
    (hl:η*τ≤B) (hu:η*(η-r)-q*max (η-r-τ) 0≤B)
    (hb:B+π≤(η-r)*Y) : d<Y := by
  by_contra! h
  have h₀ : B+π≤(η-r)*d := hb.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp))
  rcases le_total η q with hh|hh
  · have hh' : q*((η-r)*d) ≤ η*((q-r)*d) := by
      linarith only [mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hh)) (hY.trans_le h).le]
    linarith only [hh',mul_lt_mul_of_pos_left he (hr.trans_le hp),
      mul_le_mul_of_nonneg_left h₀ (hr.trans hq).le,
      mul_le_mul_of_nonneg_left hl (hr.trans hq).le,mul_le_mul_of_nonneg_right hh hπ]
  have h₁ : q*τ+(η-q)*(η-r)≤B := by
    rcases le_total (η-r-τ) 0 with hz|hz
    · linarith only [hl,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hz]
    rw [max_eq_left hz] at hu
    linarith only [hu]
  linarith only [he,h₀,h₁,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd.le),sq_nonneg (η-q)]

theorem ordered_reach (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hr:0<r) (hq:r<lowerCut f)
    (hb:∀ᵐ x:I,x<lowerCut f → rise f x≤1+(r:ℝ)-q f-t f-ρ)
    (hl:0<t f-r-total (flipOuter f)/ρ) (hπ:0≤π) (hρ:0<ρ)
    (hd:d<q f-r) (he:(q f-r)*d<q f*(t f-r-total (flipOuter f)/ρ)+π)
    (hc:LowTest f r π) :
    ∀ᵐ p:I×I,p.1<lowerCut f → lowerCut f<p.2 → 0<D f p.1 p.2 → d<D f p.1 p.2 := by
  filter_upwards [vacancy hf hc,hs.out_positive_le,
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (axis_cap hf ha hs hρ hb))]
    with p hv hp h₀ hx hy hY
  have hu := vacant_price hf ha hx hy r hl.le (by
    filter_upwards [h₀] with x ht
    linarith only [ht hx])
  have hn : N f p.1 p.2≤1-(r:ℝ) := hp hY.ne'
  exact reach_scalar (q:=q f) (r:=r) (η:=1-N f p.1 p.2)
    hr hq (by linarith only [hn]) hπ hY hd he hu.1 hu.2 (hv hx hy hY)

#print axioms ordered_reach


end Colouring.Continuum.WeightedLayer
