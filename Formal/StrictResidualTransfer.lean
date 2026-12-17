module

public import StrictResidualCap

@[expose] public section


/-! R09. Keep actual band weights when transferring the band-centre price back to the high cube. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


def bill (g : Rule) (l : I) (v:Pair) :=
  (1-centralTrace g l v)*ri g l v.2

abbrev debit (g : Rule) (l : I) := row (small g) (lowerCut g) (bill g l)

lemma bill_bd (hg : Measurable g) (l:I) : Bounded (bill g l) :=
  (Bounded.one.sub (central_bd hg _)).mul ((ri_bd hg _).comp measurable_snd)

lemma debit_bd (hg : Measurable g) (l:I) : Bounded (debit g l) :=
  row_bd (bill_bd hg l) _ _

include a hl
lemma prior_cap : ∀ᵐ ξ:I, ξ∈Strip.band g → ri g l ξ ≤ Large.gap g := by
  filter_upwards [prior_pin a hl] with ξ hξ hx
  simpa only [show row (lowerCut g) (σ l) (incomingTrace g l) ξ = 0 from hξ hx,add_zero]
    using ri_bound a hl ξ

lemma transfer :
    (∫ y in J g l, debit g l y) = ∫ ξ in Strip.band g, nA g l ξ*ri g l ξ := by
  have hi : Integrable (bill g l)
      ((volume.restrict (J g l)).prod (volume.restrict (Strip.band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (bill_bd a.flat.meas l).int.integrableOn
  have he : (∫ y in J g l, debit g l y) =
      (∫ ξ in Strip.band g, col (lowerCut g) (σ l) (bill g l) ξ) :=
    integral_integral_swap (f:=fun y ξ => bill g l (y,ξ)) hi
  rw [he]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ξ _ => ?_)
  unfold col bill
  simp only
  have hi : Integrable (fun y:I => centralTrace g l (y,ξ)) volume :=
    ((central_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int
  rw [integral_mul_const,integral_sub (integrable_const _) hi.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,massIoo (core_le a hl)]
  rfl

include b
lemma band_price :
    (∫ ξ in Strip.band g, Large.total g l ξ) ≤ Large.gap g * anchor g l +
      ∫ y in J g l, debit g l y := by
  rw [transfer a hl]
  have hi := ((nA_bd a.flat.meas l).mul (ri_bd a.flat.meas l)).int
  have he : (∫ ξ in Strip.band g, Large.total g l ξ) ≤
      ∫ ξ in Strip.band g, anchor g l + nA g l ξ*ri g l ξ := by
    refine setIntegral_mono_on (total_bd a.flat.meas l).int.integrableOn
      ((integrable_const _).add hi.integrableOn) measurableSet_Ioo ?_
    intro ξ hx
    rw [base_total,rr_band a b hl hx,cc_eq a b hl (hx.2.trans ((left_core a.term.sel).trans hl)),
      ck_band a b hl hx,anchor,mul_zero,gap_id,height_id]
    linarith only [Fwd_cost g l ξ,Bwd_cost g l ξ,
      mul_nonneg (show 0 ≤ height g l from sub_nonneg.mpr hl.le) (ri_nn g l ξ)]
  rw [integral_add (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,
    band_mass a.term.sel] at he
  exact he

#print axioms transfer
#print axioms band_price


end Colouring.Continuum.Residual
