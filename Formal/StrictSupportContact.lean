module

public import StrictSupportCash

@[expose] public section


/-! W02. At a filled residual cell, the actual outgoing price cancels against the sign of the preceding bit. -/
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


lemma center_fiber {P:T→Prop} (hp:∀ᵐ v:T,P v) :
    ∀ᵐ p:Pair,∀ᵐ i:I,P (p.1,i,p.2) := by
  have hm : MeasurePreserving (fun v:T => (v.1,v.2.2,v.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact ae_after (hm.quasiMeasurePreserving.ae hp)

include a b c
theorem trace_cost :
    ∀ᵐ v:Pair,v.1∈rightSet g l → v.2∈leftSet g l → threshold g v < σ l →
      height g l*i₀ g l ≤ (nA g l v.2-height g l)*rightCost g l v.1 ∧
      kLength g l v.1 ≤ j₀ g l+Large.gap g+leftCost g l v.2 := by
  have he := ae_rev (pair_data a b c)
  have hc := ae_fwd (pair_data a b c)
  have hd := ae_rev (direct_actual a b c)
  filter_upwards [center_fiber (c.blocks.residual.and (weak_bit c.blocks.meas c.blocks.opt)),
    measurePreserving_fst.quasiMeasurePreserving.ae hc,measurePreserving_snd.quasiMeasurePreserving.ae he,
    measurePreserving_snd.quasiMeasurePreserving.ae hd,measurePreserving_snd.quasiMeasurePreserving.ae
      (left_arm a b c)] with w hw hx hy hz hpair hx₀ hy₀' hw'
  have hx' := hx₀.1
  have hy' := hy₀'.1
  obtain ⟨v,hv,ht,h₀⟩ := sample (max_lt (child_gap a c.blocks).1 hw')
    (hw.and (hx.and (hy.and (hz.and he))))
  have hj : ∀ n,v n∈J g l := fun n => ⟨(max_lt_iff.mp (hv n).1).1,(hv n).2⟩
  have hs : ∀ n, 1 ≤ N h w.1 (v n)+D h (v n) w.2 := by
    intro n
    apply (h₀ n).1.2.2
    rw [(h₀ n).1.1 hx'.2 (hv n).2 hy'.2]
    exact fun hh => (max_lt_iff.mp (hv n).1).2.not_ge (threshold_of_bit a.flat.alt hh)
  have hi := in_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht w.1
  have hm := center_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt w.2
  have hb := before_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt w.2
  have hu : Tendsto (fun n => errIn g h l (v n)) atTop (𝓝 0) := by
    refine error_limit (H:=J g l) measurableSet_Ioo (r:=q g) (R:=rows g l)
      (F:=fun n z => N h z (v n)) (G:=fun n z => inMiss g l z (v n))
      (fun _ => ((Hessian.N_bd c.blocks.meas).comp (measurable_id.prodMk measurable_const)).meas)
      (fun _ _ => measureReal_nonneg) ?_ ?_
    · intro n
      filter_upwards [(h₀ n).2.2.2.2] with z hz hz'
      exact (hz hz' (hj n)).inc_eq.ge
    intro z hz
    exact ⟨_,k_rows a.flat.meas a.flat.alt hz.2,
      in_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht z⟩
  have hy₀ := hm.const_sub (Strip.L g l)
  constructor
  · have hh : height g l<nA g l w.2 := (hpair hy₀').1
    have hu' := le_of_tendsto_of_tendsto (hy₀.const_mul (i₀ g l))
      ((((hy₀.sub_const (height g l)).mul (hi.const_sub (u g))).add hu)) (by
        filter_upwards [hy₀.eventually (lt_mem_nhds hh)] with n hn
        refine ((h₀ n).2.2.2.1 (hj n) hy').trans (add_le_add_left
          (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (le_of_lt hn))) _)
        unfold u
        linarith only [hs n,((h₀ n).2.1 hx' (hj n)).inc_eq])
    rw [add_zero] at hu'
    change i₀ g l*nA g l w.2 ≤ (nA g l w.2-height g l)*(u g-kLength g l w.1) at hu'
    rw [show u g-kLength g l w.1=i₀ g l+rightCost g l w.1 by
      rw [i₀,α,height_id,rightCost];ring] at hu'
    linarith only [hu']
  have hu' : kLength g l w.1 ≤ u g-P₀ g l w.2 :=
    le_of_tendsto_of_tendsto' hi (hb.const_sub (u g)) fun n => by
      unfold u
      linarith only [hs n,((h₀ n).2.1 hx' (hj n)).inc_eq,((h₀ n).2.2.1 (hj n) hy').out_upper]
  rw [leftCost,j₀,β,height_id]
  linarith only [hu']

#print axioms trace_cost


end Colouring.Continuum.Residual.Arms
