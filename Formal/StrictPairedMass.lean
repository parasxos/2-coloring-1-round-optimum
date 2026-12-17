module

public import StrictPairedJoint
public import StrictPairedSupport

@[expose] public section


/-! A15. Exact mean and overlap corrections for the surviving low class. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


lemma measL (g : Rule) (l : I) : MeasurableSet (L g l) := measurableSet_Ioo
lemma measP (g : Rule) (l : I) : MeasurableSet (P g l) := measurableSet_Ioo
lemma measS (g : Rule) (l : I) : MeasurableSet (S g l) := (measL g l).union (measP g l)
lemma measR (hg : Measurable g) (l : I) : MeasurableSet (R₀ g l) :=
  (event_meas hg).inter ((measP g l).prod ((measP g l).prod (measP g l)))

variable (hl : (l:ℝ)<t g)
include a hl
lemma strip_size : lowerCut g < σ l :=
  (left_core a.term.sel).trans (unitInterval.symm_lt_symm.mpr hl)

lemma P_size : volume.real (P g l) = 1-(l:ℝ)-t g :=
  massIoo (a.term.sel.orient.trans (strip_size a hl).le)

lemma S_size : volume.real (S g l) = 1-2*(l:ℝ) := by
  have he : volume.real (L g l) = t g-(l:ℝ) := massIoo hl.le
  rw [S,measureReal_union (low_ne_high g l) (measP g l),P_size a hl,he];ring

lemma B_mass : volume.real (B₀ g l) = (1-(l:ℝ)-t g)*(t g-l)*(1-2*(l:ℝ)) := by
  have he : volume.real (L g l) = t g-(l:ℝ) := massIoo hl.le
  rw [B₀,Tree.vprod,Tree.vprod,he,P_size a hl,S_size a hl];ring

lemma hit_mass : M (hits g l) = volume.real (A₀ g l)+volume.real (B₀ g l)+M (R₀ g l) := by
  have h₁ : Disjoint (A₀ g l) (B₀ g l) := disjoint_left.mpr fun _ h h' => low_high h.1 h'.1
  have h₂ : Disjoint (A₀ g l ∪ B₀ g l) (R₀ g l) := by
    refine disjoint_left.mpr fun v h h' => ?_
    exact h.elim (fun h => low_high h.1 h'.2.1) (fun h => low_high h.2.1 h'.2.2.1)
  have mb : MeasurableSet (B₀ g l) := (measP g l).prod ((measL g l).prod (measS g l))
  rw [Tree.M,hits,measureReal_union h₂ (measR a.flat.meas l),measureReal_union h₁ mb];rfl

lemma product_mass : J (hits g l) =
    (1-(l:ℝ)-t g)*volume.real (A₀ g l)+J (R₀ g l) := by
  have h₂ : Disjoint (P g l ×ˢ A₀ g l) (both (R₀ g l)) :=
    disjoint_left.mpr fun _ h h' => low_high h.2.1 h'.2.2.1
  rw [Tree.J,hits_count a hl,measureReal_union h₂ (both_meas (measR a.flat.meas l)),
    Tree.vprod,P_size a hl];rfl

lemma R_flip : (1-2*(l:ℝ))*M (R₀ g l)-J (R₀ g l) =
    (t g-l)*(1-(l:ℝ)-t g)^3+score g g (σ l) := by
  have he : piece g g (σ l) = hcube (P g l) \ R₀ g l := by
    ext v
    change v ∉ event g ∧ v ∈ hcube (P g l) ↔
      v ∈ hcube (P g l) ∧ v ∉ event g ∩ hcube (P g l)
    rw [mem_inter_iff]
    tauto
  obtain ⟨hm,hj⟩ := interval_flip (measP g l) (measR a.flat.meas l)
    (show R₀ g l ⊆ hcube (P g l) from inter_subset_right)
  rw [score,he,hm,hj,P_size a hl]
  ring

include b
lemma A_mass : volume.real (A₀ g l) =
    (t g-l)*((q g-l)*(1-(l:ℝ)-q g)-area f) := by
  have hd : Disjoint (L g l ×ˢ Z g l) (pairSet g (σ l)) :=
    disjoint_left.mpr fun _ h h' => h.1.2.not_gt h'.1.1.1
  have he : volume.real (L g l) = t g-(l:ℝ) := massIoo hl.le
  have hz : volume.real (Z g l) = 1-(l:ℝ)-q g := massIoo (strip_size a hl).le
  rw [A₀,Tree.vprod,measureReal_union hd (pair_meas a.flat.alt _),Tree.vprod,hz,he,
    pair_mass a b (unitInterval.symm_le_symm.mpr hl.le),unitInterval.coe_symm_eq]
  ring

#print axioms A_mass
#print axioms R_flip
#print axioms product_mass

end Colouring.Continuum.OneFlat
