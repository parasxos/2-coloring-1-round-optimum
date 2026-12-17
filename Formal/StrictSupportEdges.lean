module

public import StrictSupportInsert

@[expose] public section


/-! W02. Upper prices for adding either arm are uniform across the residual. -/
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


open ResetData
lemma missed_N (hg:Measurable g) (ha:Alternating g) (hi:i<σ l) (x q:I) :
    col q (σ l) (outgoingTrace g l) x≤∫ z in Ioo q (σ l),1-bits g (z,x,i) := by
  refine setIntegral_mono_on ((outgoing_bd hg l).comp
    (measurable_id.prodMk measurable_const)).int.integrableOn
    ((Bounded.one.sub ((Collapse.bbits hg).comp
      (measurable_id.prodMk measurable_const))).int.integrableOn) measurableSet_Ioo ?_
  intro z _
  by_cases hh : outDeg g (z,x)≤l
  · have hh' : bits g (z,x,i)=0 := Hessian.W_false (fun h => cut_high ha hh hi h)
    change outgoingTrace g l (z,x)≤1-bits g (z,x,i)
    rw [hh',sub_zero]
    exact (ind_box _ _).2
  change outgoingTrace g l (z,x)≤1-bits g (z,x,i)
  rw [outgoingTrace,indicator_of_notMem (show (z,x)∉{v | outDeg g v≤l} from hh)]
  exact sub_nonneg.mpr (bits_bounds g _).2

include a b c
theorem supported_out (d:Border g l) :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈leftSet g l → D h v.1 v.2≤1-q g-outMiss g l v.1 v.2 := by
  filter_upwards [ae_after (A_zero_of a b c d),ae_after (Pins.outer a b c),
    ae_after c.blocks.residual] with v ha ho hv hx hy
  rw [show D h v.1 v.2 = ∫ w,bits h (v.1,v.2,w) from (Collapse.int_out c.blocks.meas v).symm]
  apply out_ceiling ((Collapse.bbits c.blocks.meas).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((Collapse.bbits a.flat.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) (fun _ => (bits_bounds _ _).2) le_rfl
  filter_upwards [ha,ho,hv,volume.ae_ne (small g)] with z hz hz' hh hn
  constructor
  · intro h
    cases hg:g (v.1,v.2,z) <;> simp [bits,event,indicator,hg,hh hx.2 hy.1.2 h.2]
  intro h
  refine Hessian.W_false ?_
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · exact hz'.last (a.term.sel.orient.trans_lt hy.1.1) h₀
  exact hz hx hy ⟨h₀,h⟩

lemma edges_cash (d:Border g l) :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (v.1∈rightSet g l → N h v.1 v.2-t g ≤ i₀ g l+rightCost g l v.1) ∧
      (v.2∈leftSet g l → D h v.1 v.2-q g ≤ j₀ g l+leftCost g l v.2) ∧
      Ioi (σ l) ≤ᵐ[volume] inc h v.1 v.2 ∧ Ioi (σ l) ≤ᵐ[volume] outSet h v.1 v.2 := by
  filter_upwards [supported_out a b c d,pair_data a b c,ae_before c.blocks.cube,
    ae_after (c.blocks.earlier a)] with v hv hh hi ho hx hy
  refine ⟨fun _ => ?_,fun h => ?_,?_,?_⟩
  · rw [(hh hx hy).inc_eq,i₀,α,height_id,rightCost,u]
    have he : kLength g l v.1 ≤ inMiss g l v.1 v.2 := missed_N a.flat.meas a.flat.alt hy.2 v.1 (lowerCut g)
    linarith only [he]
  · have he : P₀ g l v.2 ≤ outMiss g l v.1 v.2 :=
      missed_N (flipOuter_meas a.flat.meas) a.flat.flip.alt hx.2 v.2 (lowerCut g)
    rw [j₀,β,height_id,leftCost,u,Large.gap]
    linarith only [hv hx h,he]
  · filter_upwards [hi] with z hz h
    exact by_contra fun e => hx.2.not_gt ((hz (hx.1.trans (hx.2.trans h)) hx.1 hy.1 (.inl h)).mp e).1
  filter_upwards [ho] with z hz h
  exact hz hx.1 hy.1 (hy.2.trans h) h

#print axioms edges_cash


end Colouring.Continuum.Residual.Arms
