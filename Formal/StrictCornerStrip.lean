import StrictCornerMixed

/-! W09. Subtracting one clone in the final strip cancels both ambient degree charges. -/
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

include a b c d
theorem right_levy :
    ∀ᵐ y:I,y∈leftSet g l → (∫ z in Ioi (small g), D h y z)=
      levyR g h y + Large.gap g*(1-t g) := by
  filter_upwards [ae_fwd (Swap.band_degrees a b c d)] with y hy hx
  have he : (Ioi (small g))=ᵐ[volume] high g ∪ Strip.band g := by
    filter_upwards [volume.ae_ne (lowerCut g)] with z hz
    rcases lt_or_gt_of_ne hz with hz|hz
    · exact propext ⟨fun h => .inr ⟨h,hz⟩,fun h => h.elim (fun h => (hz.not_gt h).elim) And.left⟩
    exact propext (iff_of_true (a.term.sel.orient.trans_lt hz) (.inl hz))
  rw [setIntegral_congr_set he,setIntegral_union
    (show Disjoint (high g) (Strip.band g) from disjoint_left.mpr fun _ h h' => h'.2.not_gt h) measurableSet_Ioo
      (d_int c.blocks.meas _).integrableOn (d_int c.blocks.meas _).integrableOn]
  congr 1
  refine Mark.inside a.term.sel ?_
  filter_upwards [hy] with z hz hm
  rw [(hz hm).1 hx.1,Swap.bandBit,indicator_of_mem hx,Pi.one_apply,Large.gap]
  ring

include hw hu
theorem adjacent_last :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      commonK g h v.1 v.2-K h v.1 i-K h i v.2=C := by
  filter_upwards [Swap.basis a b c hw hu] with i hi hi'
  let A := 1-q g
  let B := 1-t g
  let d₁ := ∫ z in Ioi (σ l),D h i z
  let d₂ := ∫ z in Ioi w,N h z i
  refine ⟨1-(q g)^2-(A+(l:ℝ)-A*l-d₁)-
    (1-(w:ℝ)+B-(1-(w:ℝ))*B-d₂-Large.gap g*B),?_⟩
  have he := hi hi'
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd he),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev he),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd he),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_rev he),
    measurePreserving_snd.quasiMeasurePreserving.ae (right_levy a b c d)] with v h₁ h₂ h₃ h₄ ht hx hy
  have kl : K h v.1 i=pay h v.1 i (high g) (Ioi (σ l)) := by
    apply pay_congr c
    · filter_upwards [h₂] with z hz
      exact propext (Swap.bitEq.symm.trans (hz.R (.inl hx.1.1)))
    filter_upwards [h₁] with z hz
    exact propext (Swap.bitEq.symm.trans (hz.row (.inl hx.1.1)))
  have kr : K h i v.2=pay h i v.2 (Ioi w) (Ioi (small g)) := by
    apply pay_congr c
    · filter_upwards [h₄] with z hz
      exact propext (Swap.bitEq.symm.trans (hz.col (.inl hy.1.1)))
    filter_upwards [h₃] with z hz
    exact propext (Swap.bitEq.symm.trans (hz.L (.inl hy.1.1)))
  rw [kl,kr,pay,pay,ht hy.2,length,length,length,unitInterval.coe_symm_eq,sub_sub_cancel,
    length,commonK]
  unfold A B levyL d₁ d₂ t small q
  ring

#print axioms adjacent_last


end Colouring.Continuum.Residual.Arms
