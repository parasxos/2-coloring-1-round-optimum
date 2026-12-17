module

public import StrictWideTrial

@[expose] public section


/-! W04. A single linear charge incorporates both old and newly selected band marks. -/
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
lemma discount {p i z H η:ℝ} (hi:z ≤ i) (hz:0≤z) (hh:0≤H)
    (he:0≤η) (he':η≤H+z) (hp:p≤-H) :
    i*(H+z)*(p+η) ≤ η*z*(p+H+i) := by
  have hc : η*z ≤ i*(H+z) := by
    rw [mul_comm i]
    exact mul_le_mul he' hi hz (add_nonneg hh hz)
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg (hz.trans hi) hh) (sub_nonneg.mpr he')]

include a b c
theorem lift_upper (d:Border g l) :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → N h v.1 v.2<q g →
      i₀ g l*(height g l+Large.gap g)*(∫ z in gapSet g h l v.1 v.2,liftCost h v.1 v.2 z)
        ≤ residualN h l v.1 v.2*Large.gap g*
          (∫ z in Strip.band g ∪ (J g l \ outSet h v.1 v.2),D h v.2 z-(1-((l:ℝ)+α g l))) := by
  have h₀ : (l:ℝ)+height g l=t g := by change (l:ℝ)+(1-(l:ℝ)-(1-t g))=t g;ring
  have hi : Large.gap g ≤ i₀ g l := by unfold i₀;linarith only [d.alpha]
  have hi' : i₀ g l+height g l=α g l := sub_add_cancel _ _
  have hn := c.blocks.out_flat a
  rw [OneFlat.end_cut a b] at hn
  filter_upwards [edges_cash a b c d,measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd hn),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (Mark.pins a b c).through)]
    with v he hh hp hx hy hv
  have hl : (l:ℝ)≤N h v.1 v.2 := by
    have hh' := len_ae (he hx hy).2.2.1
    rw [length,unitInterval.coe_symm_eq,sub_sub_cancel] at hh'
    exact hh'
  have hk := sub_nonneg.mpr hl
  have hm : MeasurableSet (gapSet g h l v.1 v.2) := measurableSet_Ioi.diff (out_meas c.blocks.meas _ _)
  have he' : MeasurableSet (Strip.band g ∪ (J g l \ outSet h v.1 v.2)) :=
    measurableSet_Ioo.union (measurableSet_Ioo.diff (out_meas c.blocks.meas _ _))
  rw [←integral_indicator hm,←integral_indicator he',←integral_const_mul,←integral_const_mul]
  refine integral_mono_ae (((lift_int c.blocks.meas _ _).indicator hm).const_mul _)
    ((((d_int c.blocks.meas _).sub (integrable_const _)).indicator he').const_mul _) ?_
  filter_upwards [hh,hp,zone g l,(he hx hy).2.2.2] with z hz hp h' hs
  by_cases hu:z∈gapSet g h l v.1 v.2
  · have hb : z∈Strip.band g ∪ (J g l \ outSet h v.1 v.2) := by
      rcases h' with h|h|h|h
      · exact ((show small g<z from hu.1).not_gt h).elim
      · exact .inl h
      · exact .inr ⟨h,hu.2⟩
      exact (hu.2 (hs h)).elim
    rw [indicator_of_mem hu,indicator_of_mem hb]
    have hw : D h v.2 z≤1-t g := hz hu.1
    have hu' := discount hi (d_pos a c).le c.pos.le hk
      (show residualN h l v.1 v.2≤height g l+Large.gap g by rw [Mark.height_gap];exact sub_le_sub_right hv.le _)
      (show D h v.2 z-(1-(l:ℝ)) ≤ -height g l by linarith only [hw,h₀])
    rwa [show D h v.2 z-(1-(l:ℝ))+(N h v.1 v.2-(l:ℝ))=liftCost h v.1 v.2 z by unfold liftCost;ring,
      show D h v.2 z-(1-(l:ℝ))+height g l+i₀ g l=D h v.2 z-(1-((l:ℝ)+α g l)) by
        linarith only [hi']] at hu'
  rw [indicator_of_notMem hu,mul_zero]
  apply mul_nonneg (mul_nonneg hk (d_pos a c).le)
  by_cases hb:z∈Strip.band g ∪ (J g l \ outSet h v.1 v.2)
  · rw [indicator_of_mem hb]
    rcases hb with hb|hb
    · have hq := hp (a.term.sel.orient.trans_lt hy.1) hb
      linarith only [hq,(Mark.outX_bounds g c.blocks.meas a.term.sel (v.2,z)).1,
        Mark.height_gap g l,d.alpha]
    exact (hu ⟨a.term.sel.orient.trans_lt hb.1.1,hb.2⟩).elim
  rw [indicator_of_notMem hb]

#print axioms lift_upper


end Colouring.Continuum.Residual.Arms
