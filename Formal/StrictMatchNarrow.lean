module

public import StrictMatchTop
public import StrictMatchInterval
public import SharpMatchBlocks

@[expose] public section


/-! K09. The unvisited interval remains original and the visited strips have a bounded total gain. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (d:Selected f) (a:Source g r)
include d a
theorem narrow_piece (hu:coreD g/coreK g r≤0.30) (hl:(l:ℝ)≤coreF g r) :
    accrued g g r (σ l) ≤ (3+Sharp.κ₀)/8*(coreK g r+coreD g)^4 +
      prim g r (σ l)-prim g r (1+(r:ℝ)-t g) +
      (coreF g r-l)*coreK g r^3*GH (coreD g/coreK g r)+
      ((coreF g r-l)*coreK g r+(coreF g r-l)^2/2)*WeightedLayer.total g := by
  have hx:cEdge g r≤σ l:=by
    change (cEdge g r:ℝ)≤1-(l:ℝ)
    rw [a.edge]
    unfold coreF at hl
    linarith
  have hA:=face_integrable a.pins.state.meas r
  have hB:=price_prim_int g r
  let k := coreK g r^3*GH (coreD g/coreK g r)
  have hc : Integrable (fun w : I => coreK g r+((w:ℝ)-cEdge g r)) volume :=
    (show Continuous (fun w : I => coreK g r+((w:ℝ)-cEdge g r)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht:(∫ w in Ioo (cEdge g r) (σ l), facePrice g r w-basePrice g r w)≤
      ∫ w in Ioo (cEdge g r) (σ l),k+(coreK g r+((w:ℝ)-cEdge g r))*WeightedLayer.total g := by
    refine setIntegral_mono_on_ae (hA.sub hB).integrableOn
      ((integrable_const _).add (hc.mul_const _)).integrableOn measurableSet_Ioo ?_
    filter_upwards [face_trace a.pins.state.meas a.pins.state.alt r] with w hw hw'
    have hb:=trace_small (l:=σ w) a (by simpa only [unitInterval.symm_symm] using hw'.1) hu
    rw [riseH,unitInterval.symm_symm] at hb
    rw [hw]
    change billTrace g r (σ w) ≤ basePrice g r w + k + _ at hb
    linarith only [hb]
  rw [integral_add (integrable_const _) (hc.mul_const _).integrableOn,setIntegral_const,integral_mul_const,
    first_int _ _ hx,smul_eq_mul,massIoo hx,
    show (σ l:ℝ)-cEdge g r = coreF g r-l by rw [unitInterval.coe_symm_eq,a.edge];unfold coreF;ring] at ht
  rw [accrued,interval_total a hx]
  unfold k at ht
  linarith only [ht,interval_scale a d]

#print axioms narrow_piece
variable (c:Fresh g h r l p)
include c
omit d in
lemma total_equal :
    accrued g h r 1=accrued g g r 1 ∧ accrued g h r (σ l)=accrued g g r (σ l) := by
  have hc : changesWithin g g h 1 := by
    have my : MeasurePreserving (fun v:T => v.2.1) volume volume :=
      measurePreserving_fst.comp measurePreserving_snd
    have mz : MeasurePreserving (fun v:T => v.2.2) volume volume :=
      measurePreserving_snd.comp measurePreserving_snd
    filter_upwards [c.idle,measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
      my.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
      mz.quasiMeasurePreserving.ae ((volume.ae_ne (1:I)).and (volume.ae_ne (endT g)))]
      with v hv h₁ h₂ h₃ h'
    have hh := not_or.mp (mt hv h')
    have hu:=not_not.mp (show ¬¬_ from hh.1)
    exact ⟨⟨hu.1,lt_of_le_of_ne v.1.2.2 h₁⟩,
      ⟨a.pins.order.trans hu.2.1,lt_of_le_of_ne v.2.1.2.2 h₂⟩,
      ⟨lt_of_le_of_ne (le_of_not_gt hh.2) h₃.2.symm,lt_of_le_of_ne v.2.2.2.2 h₃.1⟩,
      fun h => (hu.2.1.not_gt h).elim⟩
  have he : piece g h (σ l) =ᵐ[volume] piece g g (σ l) := by
    filter_upwards [c.idle] with v hv
    by_cases hm : v ∈ Large.cell g (σ l)
    · have h' : h v=g v:=hv (.inl (fun h => h.2.2.elim hm.1.2.not_gt
        (fun hh=>hh.elim hm.2.1.2.not_gt hm.2.2.2.not_gt)))
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,h']
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  obtain ⟨hm,hj⟩ := stats_congr he
  refine ⟨sub_eq_zero.mp ((top_shift a a.pins.state.meas c.meas (before_full a)
    (after_full a) hc).trans (sub_eq_zero.mpr c.value)),?_⟩
  rw [accrued_eq c.meas,accrued_eq a.pins.state.meas,hm,hj]

theorem narrow_of (hu:coreD g/coreK g r≤0.30) : narrow g r l := by
  obtain ⟨he,hf⟩:=total_equal a c
  have hn:=narrow_piece d a hu c.size
  have ht:=total_prefix a c
  unfold accrued at he hf hn
  rw [he,hf] at ht
  have hb : 0≤WeightedLayer.plateauLength (flipOuter g):=sub_nonneg.mpr (plateauCut_box _).2
  have hh : WeightedLayer.plateauLength (flipOuter g)*
      ((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*WeightedLayer.plateauLength (flipOuter g)/3) ≤
      3*coreK g r*coreD g^2/16 := by
    linarith only [mul_nonneg a.positive.le (sq_nonneg (4*WeightedLayer.plateauLength (flipOuter g)-3*coreD g)),
      mul_nonneg hb (WeightedLayer.total_nonneg g)]
  unfold narrow AtPrice
  dsimp only
  linarith only [ht,hn,mul_le_mul_of_nonneg_left hh l.2.1]

#print axioms narrow_of

end Colouring.Continuum.Residual.Arms.Step

