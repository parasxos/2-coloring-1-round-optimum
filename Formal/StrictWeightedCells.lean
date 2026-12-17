module

public import StrictWeightedSplit

@[expose] public section


/-! W07. Four exact collision costs according to the two common ranks. -/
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

open Mark
variable (d:Regime g h l)
abbrev crossBill (g h: Rule) (l:I) (v:Pair) :=
  paidPrior h (breadth g l) v*paidAfter h (breadth g l) v

include a b c d
theorem bill_JJ : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    crossBill g h l v = missingIn g h l v*missingOut g h l v +
      Large.gap g*missingIn g h l v + Large.gap g*missingOut g h l v +
      Large.gap g^2-(Strip.L g l+Large.gap g)*outX g h v := by
  filter_upwards [interior a b c,hinge_in a b c d,A_mass a b c d,(pins a b c).high] with v hv hh hw hi hx hy
  rw [crossBill,prior_split a c,after_split a c,hi hx.1]
  rcases hh hx hy with ⟨hl,_⟩|⟨_,hl⟩
  · have he : Mark.incoming g h l v=0 := by linarith only [hv hx hy,hl]
    rw [prior_compl a c,he]
    ring
  rw [hw hx hy,incomingTrace,indicator_of_notMem (show v∉{v|inDeg g v≤l} from hl)]
  ring

theorem bill_JX : ∀ᵐ v:Pair,v.1∈J g l → v.2∈Strip.band g →
    crossBill g h l v = (Strip.L g l+Large.gap g)*Large.gap g -
      (Strip.L g l+Large.gap g)*outX g h v - Large.gap g*Mark.incoming g h l v := by
  filter_upwards [ae_after (Pins.outer a b c),ae_after (B a b c d),
    ae_before (A_zero_of a b c d.phase.toBorder),(pins a b c).high] with v hv hh hw hi hx hy
  have he : missingOut g h l v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv] with z hz h'
    exact sub_eq_zero.mpr (Hessian.W_true (hz.high hy.2 h'.1)).symm
  rw [crossBill,prior_split a c,after_split a c,hi hx.1,he,prior_compl a c]
  by_cases hn:v.1∈leftSet g l
  · have he' : Mark.incoming g h l v=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hw] with z hz h'
      exact Hessian.W_false (hz h' hn hy)
    rw [he'];ring
  have he' : outX g h v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hh] with z hz h'
    exact Hessian.W_false (mt (hz hx hy h').mp hn)
  rw [he'];ring

omit d in
theorem bill_XJ : ∀ᵐ v:Pair,v.1∈Strip.band g → v.2∈J g l → crossBill g h l v=0 := by
  filter_upwards [ae_before (Pins.outer a b c)] with v hv hx hy
  have he : paidPrior h (breadth g l) v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv] with z hz _
    exact sub_eq_zero.mpr (Hessian.W_true (hz.high hx.2 hy.1)).symm
  rw [crossBill,he,zero_mul]

theorem bill_XX : ∀ᵐ v:Pair,v.1∈Strip.band g → v.2∈Strip.band g →
    crossBill g h l v = (Strip.L g l+Large.gap g-β g l)*Large.gap g := by
  have hs := cube_zero_of a b c d.phase.toBorder
  filter_upwards [ae_before hs,ae_after hs,B_mass a b c d,ae_after (Pins.outer a b c)]
    with v hv hw hh hp hx hy
  have hi : inX g h v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv] with z hz h'
    exact Hessian.W_false (hz h' hx hy)
  have ho : outX g h v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw] with z hz h'
    exact Hessian.W_false (hz hx hy h')
  have he : missingOut g h l v=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hp] with z hz h'
    exact sub_eq_zero.mpr (Hessian.W_true (hz.high hy.2 h'.1)).symm
  rw [crossBill,prior_split a c,after_split a c,prior_compl a c,hi,ho,he,hh hx hy]
  ring

#print axioms bill_JJ
#print axioms bill_JX
#print axioms bill_XX


end Colouring.Continuum.Residual.Arms
