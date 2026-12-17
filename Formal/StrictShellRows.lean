module

public import StrictShellBand
public import TreeStripEarly

@[expose] public section


/-! A07. Row prices in the original high block at a surviving marker. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
variable (c : Endpoint f g e X s m) (b : Prefix f g h l p)
include c

lemma upper (hi : σ (firstLow f) < i) : lowerCut g < i := by
  have he := c.firstLow_term
  exact lt_trans (show (lowerCut g:ℝ)<1-(firstLow f:ℝ) from by
    linarith only [he.gap,show (firstLow f:ℝ) ≤ lowerCut (flipOuter g) from he.leR]) hi

include b

lemma high_rows :
    ∀ᵐ r:Pair, r.1∈J g l → r.2∈J g l →
      (∫ z, W h r.1 r.2 z) = (l:ℝ)+(∫ z in J g l, W h r.1 r.2 z)+
        (∫ ξ in band g, W h r.1 r.2 ξ) := by
  filter_upwards [ae_after (b.low_out c),ae_after (b.earlier c)] with r hr he hi hy
  let F := fun z => W h r.1 r.2 z
  have hf : Integrable F volume := ((Collapse.bbits b.meas).comp (by fun_prop)).int
  have hh : t g+vm f < q g := by
    rw [c.t_eq,c.q_eq]
    linarith only [c.active.proj.less,c.vm_cap.trans_le (min_le_right _ _)]
  have hu : (∫ z in Ioi (σ l), F z) = ∫ _ in Ioi (σ l), (1:ℝ) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [he] with z hz hz'
    exact W_true (hz hi.1 hy.1 (hy.2.trans hz') hz')
  rw [setIntegral_const,smul_eq_mul,ResetData.length,unitInterval.coe_symm_eq,sub_sub_cancel,mul_one] at hu
  have hd : (∫ z in Iio (lowerCut (flipOuter g)), F z) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hr] with z hz hz'
    exact W_false (hz (hh.trans hy.1) hz')
  change (∫ z, F z) = (l:ℝ)+(∫ z in J g l, F z)+(∫ z in band g, F z)
  rw [split hf (σ l),initial_split hf (child_gap c b).1.le,
    initial_split hf c.term.sel.orient,hu,hd]
  unfold band J
  ring

lemma old_center : ∀ᵐ i, σ (firstLow f) < i → i<σ l → ∀ᵐ y, y∈J g l →
    Stripe.row (mark h b.meas i).center y = (l:ℝ)+(∫ z in J g l, (mark h b.meas i).center (y,z))+
      (∫ ξ in band g, (mark h b.meas i).center (y,ξ)) := by
  filter_upwards [ae_rev (high_rows c b)] with i hi hiq hil
  exact hi.mono fun _ he hy => he hy ⟨upper c hiq,hil⟩

lemma old_left : ∀ᵐ i, σ (firstLow f) < i → i<σ l → ∀ᵐ y, y∈J g l →
    1-q g-(∫ z in J g l, (mark h b.meas i).I₀ (y,z))+
      (∫ ξ in band g, (mark h b.meas i).left (y,ξ)) = Stripe.row (mark h b.meas i).left y := by
  filter_upwards [ae_fwd (high_rows c b)] with i hi hiq hil
  filter_upwards [hi] with y he hy
  have hf : Integrable (fun z => W h i y z) volume := ((Collapse.bbits b.meas).comp (by fun_prop)).int
  change 1-q g-(∫ z in J g l, 1-W h i y z)+(∫ ξ in band g, W h i y ξ) =
    (∫ z, W h i y z)
  rw [he ⟨upper c hiq,hil⟩ hy,integral_sub (integrable_const _) hf.integrableOn,
    setIntegral_const,smul_eq_mul,j_mass c b,mul_one,L,unitInterval.coe_symm_eq]
  ring

#print axioms old_left
end ShellLimit

end Colouring.Continuum.Strip
