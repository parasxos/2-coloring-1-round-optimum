module

public import StrictLiftMoment

@[expose] public section


/-! W11–W18. Four placements reduced to charges on the ordered pair of shared ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

abbrev low (g:Rule) := Iio (small g)
abbrev core (g:Rule) := Ioi (small g)
abbrev head (g:Rule) := Iio (lowerCut g)
def missing (h:Rule) (p:T) := 1-bits h p

lemma split_rank (x:I) : (univ:Set I)=ᵐ[volume]Iio x∪Ioi x := by
  filter_upwards [volume.ae_ne x] with y hy
  exact iff_of_true trivial hy.lt_or_gt

lemma core_split (hs:Selected g) :
    core g=ᵐ[volume] Strip.band g∪high g := by
  filter_upwards [volume.ae_ne (lowerCut g)] with y hy
  refine ⟨fun h=>?_,fun h=> h.elim And.left (fun h =>hs.orient.trans_lt h)⟩
  rcases hy.lt_or_gt with he|he
  · exact .inl ⟨h,he⟩
  exact .inr he

lemma head_split (hs:Selected g) :
    head g=ᵐ[volume] low g∪Strip.band g := by
  filter_upwards [volume.ae_ne (small g)] with y hy
  refine ⟨fun h=>?_,fun h=> h.elim (fun h =>h.trans_le hs.orient) And.right⟩
  rcases hy.lt_or_gt with he|he
  · exact .inl he
  exact .inr ⟨he,h⟩

lemma mass_add (hv:Bounded v) (hs:MeasurableSet T₂)
    (hd:Disjoint T₁ T₂) (he:S=ᵐ[volume]T₁∪T₂) :
    mass v S=mass v T₁+mass v T₂ := by
  rw [mass,setIntegral_congr_set he,setIntegral_union hd hs hv.int.integrableOn hv.int.integrableOn]
  rfl

lemma mass_rank (hv:Bounded v) (x:I) :
    mass v univ=mass v (Iio x)+mass v (Ioi x) :=
  mass_add hv measurableSet_Ioi (disjoint_left.mpr fun y h h' => lt_asymm (show y<x from h) h') (split_rank x)

lemma mass_cut (hv:Bounded v) (hs:Selected g) :
    mass v (head g)=mass v (low g)+mass v (Strip.band g) :=
  mass_add hv measurableSet_Ioo (disjoint_left.mpr fun _ h h' => h.not_gt h'.1) (head_split hs)

lemma core_mass (hv:Bounded v) (hs:Selected g) :
    mass v (core g)=mass v (Strip.band g)+mass v (high g) :=
  mass_add hv measurableSet_Ioi (disjoint_left.mpr fun _ h h' => h.2.not_gt h') (core_split hs)

def charge (v:I→ℝ) (h:Rule) (p:Pair) :=
  before v univ (bits h) p * (mass v univ-after v univ (bits h) p)

lemma charge_bd (hv:Bounded v) (hh:Measurable h) : Bounded (charge v h) :=
  (before_bd hv MeasurableSet.univ (Collapse.bbits hh)).mul
    ((Bounded.const _).sub (after_bd hv MeasurableSet.univ (Collapse.bbits hh)))

lemma box_charge (hv:Bounded v) (hh:Measurable h) :
    value v univ (bits h) (mass v univ)=box v univ univ (charge v h) := by
  have hb:=Collapse.bbits hh
  have hi:=before_bd hv MeasurableSet.univ hb
  have ho:=after_bd hv MeasurableSet.univ hb
  have he (p:Pair) : charge v h p=
      mass v univ*before v univ (bits h) p-
        before v univ (bits h) p*after v univ (bits h) p := by unfold charge;ring
  rw [funext he]
  rw [box_sub hv ((Bounded.const _).mul hi) (hi.mul ho),box_scale,box_before hv hb]
  rfl

#print axioms box_charge


end Colouring.Continuum.Residual.Arms.Lift
