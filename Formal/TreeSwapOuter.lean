module

public import TreeSwapLink

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

lemma strip_width (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) :
    volume.real (E₁ l w)=bCut f := by
  rw [massIoo hw'.le,unitInterval.coe_symm_eq,hw]
  ring

include a b c
include d in
lemma xx_sum (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (ha:∀ᵐ v:Pair,Basis g l w A v) (T:Plan) :
    (∫ v in Strip.band g ×ˢ Strip.band g,(T.b-1)*lCost h A v)=
      (Large.gap g)^2*((T.b-1)*(bCut f+cRank g l)) := by
  have he : ∀ᵐ v:Pair,v∈Strip.band g ×ˢ Strip.band g →
      (T.b-1)*lCost h A v=(T.b-1)*(bCut f+cRank g l) := by
    filter_upwards [band_degrees a b c d,
      measurePreserving_fst.quasiMeasurePreserving.ae (c_col ha)] with v hd hc hv
    rw [lCost,hc (.inr hv.1),(hd hv.2).2 hv.1,cRank,Mark.height_gap,hw]
    ring
  rw [setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) he,setIntegral_const,
    smul_eq_mul,Tree.vprod,band_mass a.term.sel,pow_two]

lemma outside_sum (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w)
    (ha:∀ᵐ v:Pair,Basis g l w A v) :
    (∫ v in (J g l ∪ E₁ l w) ×ˢ E₁ l w,(-1)*rCost h A v)=
      (Strip.L g l+bCut f)*bCut f*(-cRank g l) := by
  have he : ∀ᵐ v:Pair,v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w → (-1)*rCost h A v= -cRank g l := by
    filter_upwards [strip_degrees a b c hw' hu,
      measurePreserving_snd.quasiMeasurePreserving.ae (c_row ha)] with v hd hc hv
    rw [rCost,hc (.inr hv.2),hd hv.1 hv.2,cRank,Mark.height_gap]
    ring
  have hd : Disjoint (J g l) (E₁ l w) := disjoint_left.mpr fun _ h h' => h.2.not_gt h'.1
  have hℓ : volume.real (J g l)=Strip.L g l := massIoo (child_gap a c.blocks).1.le
  rw [setIntegral_congr_ae ((measurableSet_Ioo.union measurableSet_Ioo).prod measurableSet_Ioo) he,
    setIntegral_const,smul_eq_mul,Tree.vprod,measureReal_union hd measurableSet_Ioo,hℓ,strip_width hw hw']

omit b in
lemma off_sum (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    (∫ v in E₁ l w ×ˢ (J g l ∪ Strip.band g),cCost B v)=
      bCut f*((Strip.L g l*(bCut f+cRank g l)+(∫ v in J g l ×ˢ J g l,T.L v)-
        Large.gap g*(∫ i in J g l,T.X i))+Large.gap g*(bCut f+cRank g l-Large.gap g*T.b)) := by
  have hq := (child_gap a c.blocks).1
  have hr := b_row a.term.sel ht ha hb
  have hc := b_col hq hw' ha hb
  have he : ∀ᵐ v:Pair,v∈E₁ l w ×ˢ J g l →
      cCost B v=bCut f+cRank g l+xL g l T v.2-Large.gap g*T.X v.2 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hc,
      measurePreserving_snd.quasiMeasurePreserving.ae hr] with v hd hc hv
    rw [cCost,hd.2 hv.1,hc.1 hv.2,cRank,Mark.height_gap,hw]
    ring
  have hx : ∀ᵐ v:Pair,v∈E₁ l w ×ˢ Strip.band g →
      cCost B v=bCut f+cRank g l-Large.gap g*T.b := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hc,
      measurePreserving_snd.quasiMeasurePreserving.ae hr] with v hd hc hv
    rw [cCost,hd.2 hv.1,hc.2 hv.2,cRank,Mark.height_gap,hw]
    ring
  have hd : Disjoint (E₁ l w ×ˢ J g l) (E₁ l w ×ˢ Strip.band g) :=
    disjoint_left.mpr fun _ h h' => h.2.1.not_gt h'.2.2
  have hℓ : volume.real (J g l)=Strip.L g l := massIoo hq.le
  have ir : Bounded (xL g l T) := row_bd ht.left.bd _ _
  rw [Set.prod_union,setIntegral_union hd (measurableSet_Ioo.prod measurableSet_Ioo)
    (c_bd B).int.integrableOn (c_bd B).int.integrableOn,
    setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) he,
    setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) hx,
    snd_int (fun i => bCut f+cRank g l+xL g l T i-Large.gap g*T.X i),
    integral_sub ((Bounded.const _).add ir).int.integrableOn
      ((Bounded.const _).mul ht.xi).int.integrableOn,
    integral_add (integrable_const _) ir.int.integrableOn,integral_const_mul,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,Tree.vprod,
    hℓ,strip_width hw hw',band_mass a.term.sel,plan_row ht]
  unfold Large.gap
  ring

#print axioms xx_sum
#print axioms outside_sum
#print axioms off_sum
end Colouring.Continuum.Residual.Arms.Swap
