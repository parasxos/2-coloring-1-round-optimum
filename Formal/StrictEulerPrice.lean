module

public import StrictEulerBill

@[expose] public section


/-! R10. Integrate the actual exterior charges of the parent at the first unvisited layer. -/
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


abbrev leftSet (g:Rule) (l:I) := H g l (β g l)
abbrev rightSet (g:Rule) (l:I) := H g l (α g l)
def paidL (g:Rule) (l:I) := ∫ y in leftSet g l, (nA g l y-height g l)*leftCost g l y
def paidR (g:Rule) (l:I) := ∫ x in rightSet g l,
    (M g l x-height g l-Large.gap g)*rightCost g l x
abbrev K₀ (g:Rule) (l:I) := Euler.rawK (u g) (Large.gap g) (height g l) (α g l) (β g l)
abbrev W₀ (g:Rule) (l:I) (S:ℝ) := Euler.rawW (u g) (Large.gap g) (height g l) (α g l) (β g l) S

include a b c
theorem charges (hα:height g l+Large.gap g≤α g l) :
    shell f g l ≤ (∫ y in leftSet g l,first g l y)+(∫ x in rightSet g l,last g l x)-
    u g*dM g l := by
  have hl : edge g<σ l := show (edge g:ℝ)<σ l from sub_pos.mp c.pos
  have hg := a.flat.meas
  let c₀ := anchor g l-height g l*Large.gap g
  let A := (leftSet g l).indicator (first g l)
  let B := (rightSet g l).indicator (last g l)
  let C := fun y => u g*M g l y
  let μ := volume.restrict (J g l)
  have ia : Integrable A μ := ((first_bd hg l).indicator (H_meas _ _ _)).int.integrableOn
  have ib : Integrable B μ := ((last_bd hg l).indicator (H_meas _ _ _)).int.integrableOn
  have ic : Integrable C μ := ((M_bd hg l).int.const_mul _).integrableOn
  have hh : (∫ y in J g l, Large.total g l y+debit g l y) ≤ ∫ y in J g l,
      c₀+A y+B y-C y := by
    refine setIntegral_mono_on_ae ((total_bd hg l).int.integrableOn.add
      (debit_bd hg l).int.integrableOn) ((((integrable_const _).add ia).add ib).sub ic)
      measurableSet_Ioo ?_
    filter_upwards [local_price a b hl c.pure,first_upper a b c,last_upper a c hα]
      with y hy h₁ h₂ hx
    refine (hy hx).trans ?_
    exact sub_le_sub (add_le_add (add_le_add_right (h₁ hx) _) (h₂ hx)) le_rfl
  erw [integral_add (total_bd hg l).int.integrableOn (debit_bd hg l).int.integrableOn,
    integral_sub (((integrable_const _).add ia).add ib) ic,integral_add ((integrable_const _).add ia) ib,
    integral_add (integrable_const _) ia,setIntegral_const,smul_eq_mul,massIoo (core_le a hl)] at hh
  dsimp only [A,B,C] at hh
  rw [integral_const_mul,integral_indicator (H_meas _ _ _),integral_indicator (H_meas _ _ _),
    Measure.restrict_restrict (H_meas _ _ _),Measure.restrict_restrict (H_meas _ _ _),
    inter_eq_self_of_subset_left (H_J _ _ _),inter_eq_self_of_subset_left (H_J _ _ _),
    show (∫ y in J g l, M g l y) = dM g l from rfl,
    show (σ l:ℝ)-lowerCut g = Strip.L g l from rfl] at hh
  rw [shell,total_eq a.flat.meas,domain,split_interval (total_bd a.flat.meas l).int
    a.term.sel.orient (core_le a hl)]
  have he : baseline f g (σ l) =
      (Strip.L g l+Large.gap g)*anchor g l-height g l*(Large.gap g*Strip.L g l) := by
    unfold anchor Strip.L Large.gap height baseline
    rw [c.pure];ring
  rw [he]
  dsimp only [c₀,leftSet,rightSet] at hh ⊢
  linarith only [hh,band_price a b hl]

#print axioms charges


end Colouring.Continuum.Residual.Arms
