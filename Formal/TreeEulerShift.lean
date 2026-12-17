module

public import TreeEulerPayout
public import StrictEulerPrefix

@[expose] public section


/-! R10. A constant translation of the interface coefficient lets us
discard the entire prefix in the second integral. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def firstPart (g h : Rule) (v : Pair) :=
  (q g-2*Large.gap g-N h v.1 v.2)*outX g h v
def secondPart (g h : Rule) (v : Pair) :=
  2*(Large.gap g-outX g h v)*N h v.1 v.2

lemma firstPart_bd (g : Rule) (hh : Measurable h) : Bounded (firstPart g h) :=
  ((Bounded.const _).sub (N_bd hh)).mul (outX_bd g hh)

lemma secondPart_bd (g : Rule) (hh : Measurable h) : Bounded (secondPart g h) :=
  ((Bounded.const _).mul ((Bounded.const _).sub (outX_bd g hh))).mul (N_bd hh)

include a b c
theorem shifted :
    (∫ v in high g ×ˢ high g, HH g h v) + (∫ v in high g ×ˢ Strip.band g, HX g h v) =
      (∫ v in high g ×ˢ high g, firstPart g h v) +
      (∫ v in high g ×ˢ Strip.band g, secondPart g h v) := by
  have hh := c.blocks.meas
  have h₁ (v : Pair) : firstPart g h v =
      HH g h v + (q g-2*Large.gap g)*outX g h v := by
    unfold firstPart HH
    ring
  have h₂ (v : Pair) : secondPart g h v =
      HX g h v - (q g-2*Large.gap g)*N h v.1 v.2 := by
    unfold secondPart HX
    ring
  have ho := in_high hh ((Residual.Pins.outer a b c).mono fun _ hv => hv.stop)
  simp_rw [h₁,h₂]
  rw [integral_add (HH_bd g hh).int.integrableOn ((outX_bd g hh).int.const_mul _).integrableOn,
    integral_sub (HX_bd g hh).int.integrableOn ((N_bd hh).int.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,ho]
  ring

omit a b c in
lemma split_first {S : Set I} (hs : MeasurableSet S) {F : Pair → ℝ} (hf : Bounded F)
    {i j : I} (hi : i≤j) :
    (∫ v in Ioi i ×ˢ S, F v) = (∫ v in Ioo i j ×ˢ S, F v)+(∫ v in Ioi j ×ˢ S, F v) := by
  have he : (Ioi i ×ˢ S) =ᵐ[volume] (Ioo i j ×ˢ S) ∪ (Ioi j ×ˢ S) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne j)] with v hv
    refine ⟨fun h => ?_,fun h => h.elim (fun h => ⟨h.1.1,h.2⟩) (fun h => ⟨hi.trans_lt h.1,h.2⟩)⟩
    exact (lt_or_gt_of_ne hv).elim (fun h' => .inl ⟨⟨h.1,h'⟩,h.2⟩) (fun h' => .inr ⟨h',h.2⟩)
  have hd : Disjoint (Ioo i j ×ˢ S) (Ioi j ×ˢ S) :=
    disjoint_left.mpr fun _ h h' => h.1.2.not_gt h'.1
  rw [setIntegral_congr_set he,setIntegral_union hd (measurableSet_Ioi.prod hs)
    hf.int.integrableOn hf.int.integrableOn]

lemma exclude_prefix :
    (∫ v in high g ×ˢ Strip.band g, secondPart g h v) =
      ∫ v in Strip.J g l ×ˢ Strip.band g, secondPart g h v := by
  rw [split_first measurableSet_Ioo (secondPart_bd g c.blocks.meas) (child_gap a c.blocks).1.le]
  have hz : (∫ v in Ioi (σ l) ×ˢ Strip.band g, secondPart g h v) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
    filter_upwards [(strip_pairs a b c).2.2.1] with v hv h
    rw [secondPart,hv h.1 h.2,sub_self,mul_zero,zero_mul]
    rfl
  rw [hz,add_zero]

#print axioms shifted
#print axioms exclude_prefix
end Colouring.Continuum.Residual.Mark
