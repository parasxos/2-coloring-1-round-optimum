module

public import StrictEulerSlack

@[expose] public section


/-! R10. Retain the actual two exterior prices on the arms before applying any chord relaxation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def first (g:Rule) (l y:I) := (nA g l y-height g l)*(P₀ g l y+Large.gap g)
def last (g:Rule) (l x:I) := (M g l x-height g l-Large.gap g)*kLength g l x

lemma first_bd (hg:Measurable g) (l:I) : Bounded (first g l) :=
  ((nA_bd hg _).sub (Bounded.const _)).mul ((P_bd hg l).add (Bounded.const _))
lemma last_bd (hg:Measurable g) (l:I) : Bounded (last g l) :=
  (((M_bd hg _).sub (Bounded.const _)).sub (Bounded.const _)).mul
    (col_bd (outgoing_bd hg l) _ _)
lemma left_bd (hg:Measurable g) (l:I) : Bounded (leftCost g l) :=
  (Bounded.const _).sub (P_bd hg l)
lemma right_bd (hg:Measurable g) (l:I) : Bounded (rightCost g l) :=
  (Bounded.const _).sub (col_bd (outgoing_bd hg l) _ _)

include a c
lemma last_upper (hα:height g l+Large.gap g ≤ α g l) :
    ∀ᵐ y:I,y∈J g l → lastGain g l y ≤ (H g l (α g l)).indicator (last g l) y := by
  have hl : edge g<σ l := show (edge g:ℝ)<σ l from sub_pos.mp c.pos
  filter_upwards [right_eq a c] with y he hy
  have hd : debit g l y ≤ Large.gap g * dA g l y := by
    rw [←dA_int a,←integral_const_mul]
    refine setIntegral_mono_on_ae ((bill_bd a.flat.meas _).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn
      ((Bounded.one.sub ((central_bd a.flat.meas _).comp
      (measurable_const.prodMk measurable_id))).int.const_mul _).integrableOn measurableSet_Ioo ?_
    filter_upwards [prior_cap a hl] with ξ hξ h
    change (1-centralTrace g l (y,ξ)) * ri g l ξ ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hξ h) (sub_nonneg.mpr (ind_box _ _).2)
  have hc : lastGain g l y≤last g l y := by
    rw [α,height_id] at hα
    unfold lastGain last
    linarith only [hd,mul_nonpos_of_nonpos_of_nonneg
      (show kLength g l y-u g+Large.gap g≤0 from by
        linarith only [hα,k_rows a.flat.meas a.flat.alt hy.2]) (dA_range a l y).1]
  by_cases hh : y∈H g l (α g l)
  · rwa [indicator_of_mem hh]
  have hv : y∈F g l := by_contra fun h => hh (he.mpr ⟨hy,h⟩)
  rw [indicator_of_notMem hh]
  refine hc.trans (mul_nonpos_of_nonpos_of_nonneg ?_ (T_nn _ _ _))
  rw [show M g l y=0 from sub_eq_zero.mpr hv.2.symm]
  linarith only [c.pos,show t g≤q g from a.term.sel.orient,
    show Large.gap g=q g-t g from rfl]

include b
lemma first_upper :
    ∀ᵐ y:I,y∈J g l → firstGain g l y ≤ (H g l (β g l)).indicator (first g l) y := by
  have hl : edge g<σ l := show (edge g:ℝ)<σ l from sub_pos.mp c.pos
  filter_upwards [left_eq a c,left_arm a b c] with y he hh hy
  by_cases h : y∈H g l (β g l)
  · rw [indicator_of_mem h,firstGain,first]
    refine (sub_le_self _ (Fwd_cost _ _ _)).trans (mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.mpr (hh h).1.le))
    rw [ri,split_row a hl (incoming_bd a.flat.meas l),add_comm]
    apply add_le_add_right
    have hh : row (small g) (lowerCut g) (incomingTrace g l) y ≤
        ∫ _ in Strip.band g,(1:ℝ) :=
      setIntegral_mono_on ((incoming_bd a.flat.meas l).comp
        (measurable_const.prodMk measurable_id)).int.integrableOn
        (integrable_const _) measurableSet_Ioo (fun _ _ => (ind_box _ _).2)
    rwa [setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel] at hh
  have hv : y∈FC g l := by_contra fun h' => h (he.mpr ⟨hy,h'⟩)
  rw [indicator_of_notMem h,firstGain,show nA g l y=0 from sub_eq_zero.mpr hv.2.symm]
  linarith only [Fwd_cost g l y,mul_nonneg c.pos.le (ri_nn g l y)]

#print axioms first_upper
#print axioms last_upper


end Colouring.Continuum.Residual.Arms
