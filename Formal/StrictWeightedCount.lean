module

public import StrictWeightedCells

@[expose] public section


/-! W07. The exact aggregate charge of the four possible pairs. -/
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
lemma raw_in (hh:Measurable h) (g:Rule) (l:I) :
    (∫ v in J g l ×ˢ J g l,missingIn g h l v)=rawMass g h l :=
  (triple_first (paid_bd hh) _ _ _).symm
lemma raw_out (hh:Measurable h) (g:Rule) (l:I) :
    (∫ v in J g l ×ˢ J g l,missingOut g h l v)=rawMass g h l :=
  (triple_last (paid_bd hh) measurableSet_Ioo).symm

include a b c d
set_option maxHeartbeats 850000 in
lemma total_JJ : (∫ v in J g l ×ˢ J g l,crossBill g h l v)=
    overlapMass g h l+2*Large.gap g*rawMass g h l+Strip.L g l^2*Large.gap g^2-
      (Strip.L g l+Large.gap g)*(Large.gap g*U g l) := by
  have hh := c.blocks.meas
  have he := setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
    ((bill_JJ a b c d).mono fun _ hv h => hv h.1 h.2)
  have hi := miss_prior_bd hh g l
  have ho := miss_after_bd hh g l
  have h₀ := (hi.mul ho).int
  have h₁ := hi.int.const_mul (Large.gap g)
  have h₂ := ho.int.const_mul (Large.gap g)
  have h₃ := (outX_bd g hh).int.const_mul (Strip.L g l+Large.gap g)
  erw [he,integral_sub ((((h₀.add h₁).add h₂).add (integrable_const _)).integrableOn) h₃.integrableOn,
    integral_add ((h₀.add h₁).add h₂).integrableOn (integrable_const _),
    integral_add (h₀.add h₁).integrableOn h₂.integrableOn,integral_add h₀.integrableOn h₁.integrableOn,
    setIntegral_const,integral_const_mul,integral_const_mul,integral_const_mul,raw_in hh,raw_out hh,
    A_integral a b c d,smul_eq_mul,Tree.vprod,massIoo (child_gap a c.blocks).1.le]
  unfold overlapMass Strip.L q
  ring

lemma B_integral : (∫ v in J g l ×ˢ Strip.band g,outX g h v)=Large.gap g^2*β g l := by
  have he : (∫ v in J g l ×ˢ Strip.band g,outX g h v) =
      ∫ v in Strip.band g ×ˢ Strip.band g,Mark.incoming g h l v :=
    (boxes c.blocks.meas measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo).symm
  have hm := setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
    ((B_mass a b c d).mono fun _ hv h => hv h.1 h.2)
  erw [he,hm,setIntegral_const,smul_eq_mul,Tree.vprod,band_mass a.term.sel,sq]

lemma total_JX : (∫ v in J g l ×ˢ Strip.band g,crossBill g h l v)=
    Strip.L g l*Large.gap g^2*(Strip.L g l+Large.gap g)-
      (Strip.L g l+Large.gap g)*(Large.gap g^2*β g l)-Large.gap g^2*U g l := by
  have hh := c.blocks.meas
  have he := setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
    ((bill_JX a b c d).mono fun _ hv h => hv h.1 h.2)
  have h₁ := (outX_bd g hh).int.const_mul (Strip.L g l+Large.gap g)
  have h₂ := (incoming_bd g l hh).int.const_mul (Large.gap g)
  have h₃ : (∫ v in J g l ×ˢ Strip.band g,Mark.incoming g h l v) =
      ∫ v in J g l ×ˢ J g l,outX g h v :=
    boxes hh measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
  erw [he,integral_sub ((integrable_const _).sub h₁).integrableOn h₂.integrableOn,
    integral_sub (integrable_const _) h₁.integrableOn,setIntegral_const,integral_const_mul,integral_const_mul,
    h₃,A_integral a b c d,B_integral a b c d,smul_eq_mul,Tree.vprod,
    massIoo (child_gap a c.blocks).1.le,band_mass a.term.sel]
  unfold Strip.L Large.gap q
  ring

theorem collision_count : collision h (breadth g l) =
    overlapMass g h l+2*Large.gap g*rawMass g h l+
    Large.gap g^2*((Strip.L g l+Large.gap g)^2+Strip.L g l^2)-
    (Strip.L g l+2*Large.gap g)*Large.gap g*(U g l+Large.gap g*β g l) := by
  have hj : MeasurableSet (J g l) := measurableSet_Ioo
  have hx : MeasurableSet (Strip.band g) := measurableSet_Ioo
  have hd : Disjoint (J g l) (Strip.band g) := disjoint_left.mpr fun _ h h' => h.1.not_gt h'.2
  have he := setIntegral_congr_ae (hx.prod hj)
    ((bill_XJ a b c).mono fun _ hv h => hv h.1 h.2)
  have he' := setIntegral_congr_ae (hx.prod hx)
    ((bill_XX a b c d).mono fun _ hv h => hv h.1 h.2)
  unfold collision
  erw [set_parts (joint_bd c.blocks.meas measurableSet_Ioo) hj hx hd (breadth_split a c),
    total_JJ a b c d,total_JX a b c d,he,he',integral_zero,setIntegral_const,smul_eq_mul,
    Tree.vprod,band_mass a.term.sel]
  unfold Large.gap
  ring

#print axioms collision_count


end Colouring.Continuum.Residual.Arms
