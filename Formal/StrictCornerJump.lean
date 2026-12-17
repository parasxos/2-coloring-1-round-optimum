module

public import TreeTransportCuts
public import StrictWeightedLimits

@[expose] public section


/-! W09. Every positive right section has an explicit lower bound near the initial class. -/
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
lemma nA_order (hf:Measurable g) (ha:Alternating g) (l:I) : Monotone (nA g l) := by
  intro x y he
  refine sub_le_sub_left ?_ _
  exact setIntegral_mono_on
    ((central_bd hf l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    ((central_bd hf l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    measurableSet_Ioo fun z _ => central_anti ha l (show (z,x)≤(z,y) from ⟨le_rfl,he⟩)

include a b c
theorem finite_jump : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → 0<outMiss g l v.1 v.2 →
    nA g l v.1-cRank g l ≤ outMiss g l v.1 v.2 := by
  have hn := c.blocks.out_flat a
  rw [OneFlat.end_cut a b] at hn
  filter_upwards [lift_trial a b c,pair_data a b c,hinge_in a b c (regime a b c),
    ae_after (c.blocks.residual.and (weak_bit c.blocks.meas c.blocks.opt)),measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd hn)]
    with v he hh hi hr hd hx hy hz
  have hw : q g≤N h v.1 v.2 := by
    rcases hi hx hy with ⟨hp,_⟩|⟨hp,_⟩
    · have hl := c.pos
      change 0<1-(l:ℝ)-(1-t g) at hl
      have h₁ : outMiss g l v.1 v.2=0 := by
        apply integral_eq_zero_of_ae
        rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hr,hd] with z hr hd h'
        have ht : D h v.2 z≤1-t g := hd (a.term.sel.orient.trans_lt h'.1)
        have hh : h (v.1,v.2,z)=true := by
          by_contra ht'
          linarith only [hr.2.2 ht',ht,hp,hl]
        exact sub_eq_zero.mpr (Hessian.W_true ((hr.1 hx.2 hy.2 h'.2).symm.trans hh)).symm
      exact (hz.ne' h₁).elim
    exact hp
  have hp : 0<residualN h l v.1 v.2 := sub_pos.mpr
    (lt_of_lt_of_le (by linarith only [Mark.height_gap g l,h_pos a c]) hw)
  have he' : (∫ z in gapSet g h l v.1 v.2,liftCost h v.1 v.2 z) ≤
      ∫ _ in gapSet g h l v.1 v.2,residualN h l v.1 v.2 := by
    refine setIntegral_mono_on_ae (lift_int c.blocks.meas _ _).integrableOn
      (integrable_const _) (measurableSet_Ioi.diff (out_meas c.blocks.meas _ _)) ?_
    filter_upwards [hd] with z hd h'
    have hl := c.pos
    change 0<1-(l:ℝ)-(1-t g) at hl
    unfold liftCost residualN
    linarith only [show D h v.2 z≤1-t g from hd h'.1,hl]
  have hi' : volume.real (gapSet g h l v.1 v.2)≤outMiss g l v.1 v.2+Large.gap g := by
    have hu := measureReal_mono (μ:=volume) (show gapSet g h l v.1 v.2 ⊆
        Ioi (small g) \ (Ioi (small g) ∩ outSet h v.1 v.2) from fun _ h => ⟨h.1,fun e => h.2 e.2⟩)
    have hm : Ioi (small g) ∩ outSet h v.1 v.2=ᵐ[volume] outSet h v.1 v.2 := by
      filter_upwards [(hh hx hy).out_small] with z h'
      exact ⟨And.right,fun h => ⟨h' h,h⟩⟩
    rw [measureReal_sdiff inter_subset_left (measurableSet_Ioi.inter (out_meas c.blocks.meas ..)),
      measureReal_congr hm,length] at hu
    change _ ≤ 1-t g-D h v.1 v.2 at hu
    unfold Large.gap
    linarith only [hu,(hh hx hy).out_lower]
  rw [setIntegral_const,smul_eq_mul] at he'
  have hu := (he hx hy).trans (he'.trans (mul_le_mul_of_nonneg_right hi' hp.le))
  rw [mul_comm _ (residualN h l v.1 v.2)] at hu
  unfold cRank
  linarith only [le_of_mul_le_mul_left hu hp]

#print axioms finite_jump


end Colouring.Continuum.Residual.Arms
