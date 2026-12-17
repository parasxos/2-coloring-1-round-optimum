module

public import UnequalActive
public import StrictChildLift

@[expose] public section


/-! E04. The intermediate comparison keeps the full child loss, the
cubic and the ordered square gain. No upper plateau hypothesis. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree Removal ZPlateau
namespace Intermediate
variable {f : Rule} {w : I}

def kept (f : Rule) (w : I) := ∫ x in Iic w, width f x
def gone (f : Rule) (w : I) := area f - kept f w
def loss (f : Rule) (w : I) :=
  (Sharp.binary gamma (1-2*(w:ℝ)) - completedIidOptimum (volume : Measure I))/2 +
    Child.highLoss f w (1-2*(w:ℝ))

lemma kept_total (h : Selected f) (hw : w ≤ lowerCut f) :
    Removal.total f 1 w = (w:ℝ)*q f + kept f w := by
  have e : (∫ i in Iic w, margin f 1 i) = ∫ i in Iic w, q f + width f i := by
    apply setIntegral_congr_ae measurableSet_Iic
    filter_upwards [volume.ae_ne (lowerCut f),width_trace h.meas h.alt h.min] with i hn hi
    intro hy
    rw [hi (lt_of_le_of_ne (le_trans hy hw) hn),margin]
    ring
  rw [Removal.total,e,integral_add (integrable_const _) (width_int h.meas h.alt).integrableOn,
    setIntegral_const,smul_eq_mul,int_len,kept]

lemma strip_mass (h : Selected f) (hw : w ≤ lowerCut f) :
    volume.real (traceStrip f w) = (w:ℝ)*(q f-w) + kept f w := by
  rw [strip_value h.alt hw,kept_total h hw]
  ring

lemma loss_identity (h : Selected f) (hw : 2*(w:ℝ) ≤ 1) :
    loss f w = (w:ℝ)*j f + (w:ℝ)^2 - (w:ℝ)^3 + (w:ℝ)^4 -
        (∫ p in block w, Removal.payoff f 1 p) + P₂ f w := by
  have hp := no_peak_of h.alt (h.response.mono (fun _ hx => hx.mp)) (s:=w) (by linarith)
  have he := pair_deletion h.meas h.best hp
  dsimp only at he
  rw [one_mul,one_mul,mul_one,h.euler] at he
  have hr : completedIidOptimum (volume : Measure I) = 1 - 2*M (event f) + 2*J (event f) :=
    h.score.symm.trans (agreement_event h.meas)
  unfold loss Child.highLoss Sharp.binary
  dsimp only
  linarith only [he,hr]

private lemma regroup {w t q A B a j J M L P T O G : ℝ}
    (hj : j = q*t*(1-q-t) - t*A - q*B + J)
    (hl : L = w*j+w^2-w^3+w^4-M+P)
    (hm : w*t-(t^2+B)*(w*q+a) + (w-t)*(t+(w-t)*(1-w)-(1-w)*t*w-T-O-
      (w*(q-w)+a)*t) + (w-t)*G ≤ M) :
    L ≤ P+w*J+w*t*((1-q-t)*(q-w)-(A-a))+a*B + w^2*(w-t)^2+
      (w-t)*(T+O-G) := by
  linarith only [congrArg (w * ·) hj,hl,hm]

theorem compare (h : Selected f) (ht : lowerCut (flipOuter f) ≤ w)
    (hw : w ≤ lowerCut f) (hp : 2*(w:ℝ) ≤ 1) :
    let l := lowerCut (flipOuter f)
    let δ := (w:ℝ)-t f
    loss f w ≤ P₂ f w + (w:ℝ)*penalty f 1 +
      (w:ℝ)*t f*(u f*(q f-w)-gone f w) + kept f w*area (flipOuter f) +
      (w:ℝ)^2*δ^2 + δ*(cubic f l w + active f l w - ∫ x in Ioc l w, surplus f 1 w x) := by
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.min.1 g hg.nullMeasurable
  have hm := three_trials h.meas h.alt ho ht
  rw [total_at_cut (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min),kept_total h hw,strip_mass h hw] at hm
  exact regroup (q:=q f) (t:=t f) (w:=(w:ℝ)) h.area_identity (loss_identity h hp) hm

end Intermediate
end Colouring.Continuum
#print axioms Colouring.Continuum.Intermediate.compare
