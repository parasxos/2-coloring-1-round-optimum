module

public import StrictHingeData

@[expose] public section


/-! W05. Equality of the support length on the initial interval fills each allowed section. -/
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

variable (d:Regime g h l)
lemma full_mask {S T:Set I} {p:I→Prop} (hs:MeasurableSet S) (ht:MeasurableSet T)
    (hp:MeasurableSet {z|p z}) (he:∀ z,z∈S→p z→z∈T)
    (hw:(∫ z in S,{z|p z}.indicator (1:I→ℝ) z)=volume.real T) :
    ∀ᵐ z:I,z∈T→p z := by
  rw [integral_indicator_one hp,measureReal_def,Measure.restrict_apply hp] at hw
  have hm := set_same (hp.inter hs) ht (fun z hz => he z hz.2 hz.1) hw
  filter_upwards [hm] with z hz h'
  exact (hz.mpr h').1

lemma mask_transfer {S T:Set I} {p:Pair→Prop}
    (hs:MeasurableSet S) (ht:MeasurableSet T) (hp:MeasurableSet {z|p z})
    (he:∀ᵐ x:I,x∈S → ∀ᵐ y:I,y∈T → p (x,y)) :
    ∀ᵐ z:Pair,z.1∈S → z.2∈T → p z := by
  have hm : MeasurableSet {v:Pair|v.1∈S → v.2∈T → p v} := by
    simp only [imp_iff_not_or]
    exact (hs.preimage measurable_fst).compl.union
      ((ht.preimage measurable_snd).compl.union hp)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [he] with x hx
  by_cases hh : x∈S
  · filter_upwards [hx hh] with y hy _ h
    exact hy h
  exact Eventually.of_forall fun _ h => (hh h).elim

include a c d
theorem level_in :
    ∀ᵐ v:Pair,v.1∈initial g l → v.2∈J g l \ leftSet g l → inDeg g v≤l := by
  apply mask_transfer (H_meas ..) (measurableSet_Ioo.diff (H_meas ..))
    (measurableSet_le (inDeg_meas a.flat.meas) measurable_const)
  filter_upwards [d.levels] with x hx hi
  have he := full_mask (S:=J g l) (T:=FC g l) (p:=fun y => inDeg g (x,y)≤l) measurableSet_Ioo
    (fullCols_meas (central_bd a.flat.meas l) _ _)
    ((measurableSet_le (inDeg_meas a.flat.meas) (measurable_const (a:=l))).preimage
      (measurable_const.prodMk measurable_id)) (fun y hy => in_support a.flat.alt hi.1.2 hy)
    (hx hi).1
  filter_upwards [he,left_eq a c] with y hy hh h
  exact hy (by_contra fun e => h.2 (hh.mpr ⟨h.1,e⟩))

theorem level_out :
    ∀ᵐ v:Pair,v.1∈J g l \ rightSet g l → v.2∈initial g l → outDeg g v≤l := by
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume :=
    Measure.measurePreserving_swap
  have he : ∀ᵐ v:Pair,v.1∈initial g l → v.2∈J g l \ rightSet g l → outDeg g v.swap≤l := by
    apply mask_transfer (H_meas ..) (measurableSet_Ioo.diff (H_meas ..))
      (measurableSet_le ((outDeg_meas a.flat.meas).comp measurable_swap) measurable_const)
    filter_upwards [d.levels] with x hx hi
    have hu := full_mask (S:=J g l) (T:=F g l) (p:=fun y => outDeg g (y,x)≤l) measurableSet_Ioo
      (fullRows_meas (central_bd a.flat.meas l) _ _)
      ((measurableSet_le (outDeg_meas a.flat.meas) (measurable_const (a:=l))).preimage
        (measurable_id.prodMk measurable_const)) (fun y hy => out_support a.flat.alt hy hi.1.2)
      (hx hi).2
    filter_upwards [hu,right_eq a c] with y hy hh h
    exact hy (by_contra fun e => h.2 (hh.mpr ⟨h.1,e⟩))
  exact (mp.quasiMeasurePreserving.ae he).mono fun _ hv hx hy => hv hy hx

#print axioms level_in
#print axioms level_out


end Colouring.Continuum.Residual.Arms
