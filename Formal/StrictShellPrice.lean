module

public import StripMark
public import StrictResetIn

@[expose] public section


/-! A07. Upper prices for the surviving outgoing decisions. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

theorem out_price : ∀ᵐ r:Pair, D h r.1 r.2 ≤ 1-t g+μ g r.2 := by
  have mp : MeasurePreserving (fun v:T => (v.2.2,v.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp measurePreserving_snd
  filter_upwards [ae_after b.idle,ae_after (mp.quasiMeasurePreserving.ae
    (Terminal.graph_null (upperTrace_mono a.flat.flip.alt).measurable)),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with v he hu hn
  have hh : {x | h (v.1,v.2,x) = true} ≤ᵐ[volume]
      Ici (lowerCut (flipOuter g)) ∪ {x | x<lowerCut (flipOuter g) ∧ v.2<upperTrace (flipOuter g) x} := by
    filter_upwards [he,hu] with x hx hx' hv
    rcases le_or_gt (lowerCut (flipOuter g)) x with h'|h'
    · exact Or.inl h'
    have hg : flipOuter g (x,v.2,v.1) = true := (hx (Or.inr h')).symm.trans hv
    exact Or.inr ⟨h',lt_of_le_of_ne
      ((threshold_of_bit a.flat.flip.alt hg).trans
        (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.1.2.2 hn))) hx'⟩
  have hh' := (len_ae hh).trans (measureReal_union_le _ _)
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)] at hh'
  exact hh'

theorem paid_price : ∀ᵐ r:Pair, r.1 ∈ band g → r.2 ∈ band g →
    D h r.1 r.2 ≤ 1-l ∧ (t g+vm f < (r.2:ℝ) → D h r.1 r.2 ≤ 1-t g) := by
  filter_upwards [b.out_flat a,b.out_cap a] with v hv hv' _ hy
  exact ⟨(hv hy.1).trans (sub_le_sub_left (show (l:ℝ) ≤ firstLow f from b.flat) _),hv'⟩

end Prefix
#print axioms Prefix.out_price
#print axioms Prefix.paid_price

end Colouring.Continuum.Strip
