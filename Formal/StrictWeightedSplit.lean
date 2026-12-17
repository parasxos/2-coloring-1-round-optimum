module

public import StrictWeightedRaw
public import SharpSupportBlocks

@[expose] public section


/-! W07. Split each pair by the two residual subintervals. -/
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

variable {S T₁ T₂:Set I} {V:Pair→ℝ}
lemma set_parts (hv:Bounded V) (hs:MeasurableSet T₁) (ht:MeasurableSet T₂)
    (hd:Disjoint T₁ T₂) (he:S=ᵐ[volume] T₁∪T₂) :
    (∫ v in S ×ˢ S,V v) = (∫ v in T₁ ×ˢ T₁,V v)+(∫ v in T₁ ×ˢ T₂,V v)+
      ((∫ v in T₂ ×ˢ T₁,V v)+(∫ v in T₂ ×ˢ T₂,V v)) := by
  have he' : (S ×ˢ S)=ᵐ[volume] ((T₁∪T₂) ×ˢ (T₁∪T₂)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with v hx hy
    exact and_congr hx hy
  have hi (A:Set I) : Disjoint (A ×ˢ T₁) (A ×ˢ T₂) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp hd h.2 h'.2
  have hj : Disjoint (T₁ ×ˢ (T₁∪T₂)) (T₂ ×ˢ (T₁∪T₂)) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp hd h.1 h'.1
  rw [setIntegral_congr_set he',Set.union_prod,setIntegral_union hj (ht.prod (hs.union ht))
    hv.int.integrableOn hv.int.integrableOn,Set.prod_union,Set.prod_union,
    setIntegral_union (hi T₁) (hs.prod ht) hv.int.integrableOn hv.int.integrableOn,
    setIntegral_union (hi T₂) (ht.prod ht) hv.int.integrableOn hv.int.integrableOn]

lemma in_out_split (hh:Measurable h) (S:Set I) :
    (∫ v in S ×ˢ S,paidPrior h S v)=upperMass h S :=
  (triple_first (paid_bd hh) S S S).symm

lemma miss_prior_bd (hh:Measurable h) (g:Rule) (l:I) : Bounded (missingIn g h l) :=
  prior_bd hh measurableSet_Ioo
lemma miss_after_bd (hh:Measurable h) (g:Rule) (l:I) : Bounded (missingOut g h l) :=
  after_bd hh measurableSet_Ioo
lemma joint_bd (hh:Measurable h) (hs:MeasurableSet S) :
    Bounded (fun v => paidPrior h S v*paidAfter h S v) :=
  (prior_bd hh hs).mul (after_bd hh hs)

include a c
lemma breadth_split :
    breadth g l=ᵐ[volume] J g l ∪ Strip.band g := by
  filter_upwards [volume.ae_ne (lowerCut g)] with x hx
  refine ⟨fun h => ?_,fun h => h.elim
    (fun h => ⟨a.term.sel.orient.trans_lt h.1,h.2⟩) (fun h => ⟨h.1,h.2.trans (child_gap a c.blocks).1⟩)⟩
  rcases lt_or_gt_of_ne hx with hl|hl
  · exact .inr ⟨h.1,hl⟩
  exact .inl ⟨hl,h.2⟩

lemma prior_split (v:Pair) :
    paidPrior h (breadth g l) v=Large.gap g-Mark.inX g h v+missingIn g h l v := by
  unfold paidPrior
  erw [split_interval ((paid_bd c.blocks.meas).comp
    (measurable_id.prodMk measurable_const)).int a.term.sel.orient (child_gap a c.blocks).1.le,
    integral_sub (integrable_const _) ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel]
  rfl

lemma after_split (v:Pair) :
    paidAfter h (breadth g l) v=Large.gap g-Mark.outX g h v+missingOut g h l v := by
  unfold paidAfter
  erw [split_interval ((paid_bd c.blocks.meas).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int
      a.term.sel.orient (child_gap a c.blocks).1.le,
    integral_sub (integrable_const _) ((Collapse.bbits c.blocks.meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel]
  rfl

lemma prior_compl (v:Pair) : missingIn g h l v=Strip.L g l-Mark.incoming g h l v := by
  unfold missingIn
  erw [integral_sub (integrable_const _) ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,massIoo (child_gap a c.blocks).1.le]
  rfl

#print axioms after_split
#print axioms set_parts


end Colouring.Continuum.Residual.Arms
