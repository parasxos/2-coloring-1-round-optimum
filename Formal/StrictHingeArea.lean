module

public import StrictHingePins

@[expose] public section


/-! W05. Exact area of the two saturated cross sections. -/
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
lemma area_indicator {P:Pair→Prop} (S:Set Pair) (hp:MeasurableSet {v|P v}) :
    volume.real (S∩{v|P v}) = ∫ v in S,{v|P v}.indicator (1:Pair→ℝ) v := by
  rw [integral_indicator_one hp,measureReal_def,measureReal_def,Measure.restrict_apply hp,inter_comm]

include a b c d
theorem U_area :
    volume.real ((J g l ×ˢ J g l) ∩ {v|inDeg g v≤l})=U g l := by
  have he : ((J g l ×ˢ J g l) ∩ {v|inDeg g v≤l})=ᵐ[volume]
      ((leftSet g l ×ˢ J g l) ∩ {v|inDeg g v≤l}) := by
    filter_upwards [in_region a b c d] with v hv
    exact ⟨fun h => ⟨⟨(hv h.1.1 h.1.2 h.2).1,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩⟩
  rw [measureReal_congr he,area_indicator _ (measurableSet_le (inDeg_meas a.flat.meas) measurable_const)]
  change (∫ v in leftSet g l ×ˢ J g l,incomingTrace g l v)=_
  have hi := (incoming_bd a.flat.meas l).int
  erw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ hi.integrableOn]
  change (∫ x in leftSet g l,P₀ g l x)=U g l
  unfold U A₀ leftCost
  rw [integral_sub (integrable_const _) (P_bd a.flat.meas _).int.integrableOn,setIntegral_const,
    smul_eq_mul,leftSet,H_mass (β_pos a c).le (β_cap _ _),sub_sub_cancel]

theorem V_area :
    volume.real ((J g l ×ˢ J g l) ∩ {v|outDeg g v≤l})=V g l := by
  have he : ((J g l ×ˢ J g l) ∩ {v|outDeg g v≤l})=ᵐ[volume]
      ((J g l ×ˢ rightSet g l) ∩ {v|outDeg g v≤l}) := by
    filter_upwards [out_region a b c d] with v hv
    exact ⟨fun h => ⟨⟨h.1.1,(hv h.1.1 h.1.2 h.2).2⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩
  rw [measureReal_congr he,area_indicator _ (measurableSet_le (outDeg_meas a.flat.meas) measurable_const)]
  change (∫ v in J g l ×ˢ rightSet g l,outgoingTrace g l v)=_
  have hi := (outgoing_bd a.flat.meas l).int
  erw [Measure.volume_eq_prod (α:=I) (β:=I),← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict];exact hi.integrableOn)]
  change (∫ x in rightSet g l,kLength g l x)=V g l
  unfold V B₀ rightCost
  rw [integral_sub (integrable_const _) (col_bd (outgoing_bd a.flat.meas l) _ _).int.integrableOn,
    setIntegral_const,smul_eq_mul,rightSet,H_mass (α_pos c).le (α_cap _ _),sub_sub_cancel]

#print axioms U_area
#print axioms V_area


end Colouring.Continuum.Residual.Arms
