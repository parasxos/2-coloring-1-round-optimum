module

public import TreeEulerClone

@[expose] public section


/-! R10. Fubini gives a marked-pair formula without changing the rule. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip
open Collapse (Bounded)

variable {h : Rule} (g : Rule) (hh : Measurable h)

def mark (g : Rule) : I → ℝ := (Strip.band g).indicator 1
def centered (g h : Rule) (p : Pair) :=
  (mark g p.1 + mark g p.2) * localPay h p
def sides (g h : Rule) (p : Pair) :=
  inX g h p*(1-D h p.1 p.2)-N h p.1 p.2*outX g h p
def payout (g h : Rule) (p : Pair) := centered g h p + sides g h p

lemma mark_bd : Bounded (mark g) := Bounded.one.indicator measurableSet_Ioo
include hh
lemma inX_bd : Bounded (inX g h) :=
  Large.slot_bd ((Collapse.bbits hh).comp measurable_swap) _ _
lemma outX_bd : Bounded (outX g h) :=
  Large.slot_bd ((Collapse.bbits hh).comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))) _ _
lemma sides_bd : Bounded (sides g h) :=
  ((inX_bd g hh).mul ((Bounded.const _).sub (D_bd hh))).sub
    ((N_bd hh).mul (outX_bd g hh))
lemma centered_bd : Bounded (centered g h) :=
  (((mark_bd g).comp measurable_fst).add ((mark_bd g).comp measurable_snd)).mul (localPay_bd hh)
lemma payout_bd : Bounded (payout g h) :=
  (centered_bd g hh).add (sides_bd g hh)

lemma outside :
    (∫ x in Strip.band g, ∫ p, sidePay h x p) = ∫ p, sides g h p := by
  have hh' : Integrable (fun v:I×Pair => sidePay h v.1 v.2)
      ((volume.restrict (Strip.band g)).prod volume) := by
    conv => rhs; rhs; rw [← Measure.restrict_univ (μ := (volume : Measure Pair))]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (sidePay_bd hh).int.integrableOn
  rw [integral_integral_swap (f:=sidePay h) hh']
  apply integral_congr_ae
  filter_upwards with p
  have hL : Bounded (fun x => W h x p.1 p.2) :=
    (Collapse.bbits hh).comp (measurable_id.prodMk measurable_const)
  have hR : Bounded (fun x => W h p.1 p.2 x) :=
    (Collapse.bbits hh).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [sides,inX,outX]
  simp only [sidePay]
  rw [integral_sub (hL.int.mul_const _).integrableOn (hR.int.const_mul _).integrableOn,
    integral_mul_const,integral_const_mul]

lemma midpoints :
    (∫ x in Strip.band g, centerPay h x) = ∫ p, centered g h p := by
  have hm := mark_bd g
  have hl := localPay_bd hh
  have h₁ : Bounded (fun p:Pair => mark g p.1*localPay h p) :=
    (hm.comp measurable_fst).mul hl
  have h₂ : Bounded (fun p:Pair => mark g p.2*localPay h p) :=
    (hm.comp measurable_snd).mul hl
  unfold centerPay centered
  simp_rw [add_mul]
  erw [integral_add h₁.int h₂.int,integral_add hl.row.int.integrableOn
    (hl.comp measurable_swap).row.int.integrableOn,Measure.volume_eq_prod,
    integral_prod _ h₁.int,integral_prod_symm _ h₂.int]
  simp only [integral_const_mul]
  have hs (F : I → ℝ) : (∫ x, mark g x*F x) = ∫ x in Strip.band g, F x := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x∈Strip.band g <;> simp [mark,hx]
  exact congrArg₂ (· + ·) (hs _).symm (hs _).symm

theorem payout_eq (hg : Selected g) (ho : Optimal 0 h) :
    (∫ p, payout g h p) =
      Large.gap g*(3*Tree.M (event h)-4*Tree.J (event h)) := by
  have hs := (Split.best hh ho).clone_constant (event_meas hh)
  have hi : Integrable (fun x => ∫ p, sidePay h x p) volume :=
    (show Integrable (fun v:I×Pair => sidePay h v.1 v.2)
      ((volume : Measure I).prod volume) from (sidePay_bd hh).int).integral_prod_left
  unfold payout
  rw [integral_add (centered_bd g hh).int (sides_bd g hh).int,
    ← midpoints g hh,← outside g hh,← integral_add (centerPay_bd hh).int.integrableOn hi.integrableOn]
  have he : (∫ _ in Strip.band g, 3*Tree.M (event h)-4*Tree.J (event h)) =
      Large.gap g*(3*Tree.M (event h)-4*Tree.J (event h)) := by
    rw [setIntegral_const,smul_eq_mul,band_mass hg]
  rw [← he]
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [hs] with x hx _
  rw [← single hh,hx,mul_one]

#print axioms payout_eq
end Colouring.Continuum.Residual.Mark
