module

public import StrictCornerAcross

@[expose] public section


/-! W09. The full two-slot Hessian bound by direct subtraction of the last-strip action. -/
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

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)

include a b c d hw hu
lemma outer_last :
    ∀ᵐ i:I,i∈E₁ l w → ∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      Hessian.outer h v.1 v.2=Hessian.outer h v.1 i+Hessian.outer h i v.2-Hessian.outer h i i := by
  filter_upwards [anchored_change a b c d hw hu] with i hi hi'
  have hh := (Hessian.outer_bd c.blocks.meas).meas
  refine mask_transfer (cradle_meas ..) (cradle_meas ..)
    (measurableSet_eq_fun hh (((hh.comp (measurable_fst.prodMk measurable_const)).add
      (hh.comp (measurable_const.prodMk measurable_snd))).sub measurable_const)) ?_
  filter_upwards [hi hi',no_chain a b c d] with x hx hw' hx'
  filter_upwards [hi hi',hw' hx'.1] with y hy hv hy'
  exact vanish_cross c.blocks.meas (child_gap a c.blocks).1 w (hx hx'.1.1) (hy hy'.1.1) (hv hy'.2)

def lowCharge (g:Rule) (l x:I) := j₀ g l*rightCost g l x+i₀ g l*leftCost g l x
def toll (g:Rule) (l x y:I) := rightCost g l x*leftCost g l y+rightCost g l y*leftCost g l x
def lowBase (g:Rule) (l:I) := price g*(rows g l+cols g l)-rows g l*cols g l+Large.gap g*cols g l
omit a b c d hw hu in
lemma contract_sum (g:Rule) (l x y:I) :
    contract g l x y+contract g l y x=
      2*lowBase g l-lowCharge g l x-lowCharge g l y-toll g l x y := by
  unfold contract lowBase lowCharge toll rightCost leftCost i₀ j₀ α β
  rw [height_id,price]
  ring

def axisKernel (g h:Rule) (l i x:I) := kernel h x i-lowCharge g l x

theorem anchored_F₂ :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      (C+contract g l v.1 v.2 ≤ F₂ h v.1 v.2-F₂ h v.1 i-F₂ h i v.2) ∧
      (v.1∈narrow g l → v.2∈narrow g l → v.1∈initial g l ∨ v.2∈initial g l →
        C+contract g l v.1 v.2 = F₂ h v.1 v.2-F₂ h v.1 i-F₂ h i v.2) := by
  filter_upwards [adjacent_last a b c d hw hu,middle_last a b c hw hu,
    outer_last a b c d hw hu] with i hi hv ho hi'
  obtain ⟨A,hA⟩ := hi hi'
  obtain ⟨B,hB⟩ := hv hi'
  refine ⟨A+B+Hessian.outer h i i,?_⟩
  filter_upwards [hA,hB,ho hi',contract_le a b c d,contract_eq a b c d,
    z_floor a b c,z_initial a b c d] with v ha hb ho hl he hz hi hx hy
  unfold F₂
  constructor
  · linarith only [ha hx hy,hb hx hy,ho hx hy,hl hx.1.1 hy.1.1,hz]
  intro hx' hy' he'
  linarith only [ha hx hy,hb hx hy,ho hx hy,he hx' hy' he',hi hx hy he']

theorem anchored_kernel :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      (C+axisKernel g h l i v.1+axisKernel g h l i v.2-toll g l v.1 v.2 ≤ kernel h v.1 v.2) ∧
      (v.1∈narrow g l → v.2∈narrow g l → v.1∈initial g l ∨ v.2∈initial g l →
        C+axisKernel g h l i v.1+axisKernel g h l i v.2 = kernel h v.1 v.2) := by
  filter_upwards [anchored_F₂ a b c d hw hu] with i hi hi'
  obtain ⟨C,hC⟩ := hi hi'
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume :=
    Measure.measurePreserving_swap
  refine ⟨2*C+2*lowBase g l-2*Hessian.m₁ h i+12*Hessian.value h,?_⟩
  filter_upwards [hC,mp.quasiMeasurePreserving.ae hC,
    measurePreserving_fst.quasiMeasurePreserving.ae (initial_narrow a b c d),
    measurePreserving_snd.quasiMeasurePreserving.ae (initial_narrow a b c d)]
    with v hv hw hi hj hx hy
  unfold axisKernel kernel
  have he := hw hy hx
  simp only [Prod.swap] at he
  constructor
  · linarith only [(hv hx hy).1,he.1,contract_sum g l v.1 v.2]
  intro hx' hy' hh
  have ht : toll g l v.1 v.2=0 := by
    rcases hh with hh|hh
    · simp [toll,(hi hh).2.1,(hi hh).2.2]
    simp [toll,(hj hh).2.1,(hj hh).2.2]
  linarith only [(hv hx hy).2 hx' hy' hh,he.2 hy' hx' hh.symm,contract_sum g l v.1 v.2,ht]

#print axioms anchored_F₂
#print axioms anchored_kernel


end Colouring.Continuum.Residual.Arms
