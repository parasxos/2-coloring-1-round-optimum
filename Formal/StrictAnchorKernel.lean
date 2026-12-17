module

public import StrictAnchorLeft
public import StrictAnchorRight

@[expose] public section


/-! W00. Exact mixed kernel for every low rank. -/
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
theorem exact_F₂ :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      (C+contract g l v.1 v.2 ≤ F₂ h v.1 v.2-F₂ h v.1 i-F₂ h i v.2) ∧
      (v.2∈initial g l →
        C+contract g l v.1 v.2+extraL g l v.1 = F₂ h v.1 v.2-F₂ h v.1 i-F₂ h i v.2) ∧
      (v.1∈initial g l →
        C+contract g l v.1 v.2+extraR g l v.2 = F₂ h v.1 v.2-F₂ h v.1 i-F₂ h i v.2) := by
  filter_upwards [adjacent_last a b c d hw hu,middle_last a b c hw hu,
    outer_last a b c d hw hu] with i hi hv ho hi'
  obtain ⟨A,hA⟩ := hi hi'
  obtain ⟨B,hB⟩ := hv hi'
  refine ⟨A+B+Hessian.outer h i i,?_⟩
  filter_upwards [hA,hB,ho hi',contract_le a b c d,cross_left a b c d,cross_right a b c d,
    z_floor a b c,z_initial a b c d] with v ha hb ho hl he hf hz hi hx hy
  unfold F₂
  constructor
  · linarith only [ha hx hy,hb hx hy,ho hx hy,hl hx.1.1 hy.1.1,hz]
  constructor
  · intro hm
    linarith only [ha hx hy,hb hx hy,ho hx hy,he hx.1 hm,hi hx hy (.inr hm)]
  intro hm
  linarith only [ha hx hy,hb hx hy,ho hx hy,hf hm hy.2,hi hx hy (.inl hm)]

theorem exact_kernel :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      (C+axisKernel g h l i v.1+axisKernel g h l i v.2-toll g l v.1 v.2 ≤ kernel h v.1 v.2) ∧
      (v.2∈initial g l →
        C+axisKernel g h l i v.1+extra g l v.1+axisKernel g h l i v.2 = kernel h v.1 v.2) := by
  filter_upwards [exact_F₂ a b c d hw hu] with i hi hi'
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
  intro hh
  have ht : toll g l v.1 v.2=0 := by
    simp [toll,(hj hh).2.1,(hj hh).2.2]
  unfold extra
  linarith only [(hv hx hy).2.1 hh,he.2.2 hh,contract_sum g l v.1 v.2,ht]

#print axioms exact_F₂
#print axioms exact_kernel


end Colouring.Continuum.Residual.Arms
