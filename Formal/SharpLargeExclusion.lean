module

public import SharpLargeLinear
public import SharpLargePush
public import LargeBoundary
public import TreeStripBase

@[expose] public section


/-! A12 and A13. The pure extension has exactly the old objective
under the unrestricted input law. Its repeated application rules out
a large gap at a one-sided flat endpoint. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l r : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b c d hr
theorem trial_optimal : Optimal 0 (trial g h r (σ l)) := by
  have hm := trial_meas a.flat.alt c.meas r (σ l)
  have he := (Split.best c.meas c.opt).insertion_zero (event_meas c.meas)
  obtain ⟨ι,hι,_,_,hs⟩ := substitute a b c d hr he
  have hl := converge c.meas hs
  have hi : (∫ v, reward (trial g h r (σ l)) v - reward h v) = 0 := by
    refine tendsto_nhds_unique hl (tendsto_nhds_of_eventually_eq ?_)
    exact Eventually.of_forall (fun n => sum_zero c.meas c.opt (hι n) l r)
  rw [integral_sub (reward_int hm) (reward_int c.meas),int_reward hm,int_reward c.meas] at hi
  intro u hu
  refine le_trans ?_ (c.opt u hu)
  simp only [point,tilt,agreement_event hm,agreement_event c.meas]
  unfold mean event
  unfold Tree.M event at hi
  linarith only [hi]

omit d hr in
theorem push (hd : 0.08 < q f-t f) (hl : (l:ℝ)<t f) :
    ∃ h' l' p', Prefix f g h' l' p' ∧ (l':ℝ)<t f ∧ (l':ℝ)-l=bCut f := by
  have d := large_active a b c hd hl
  obtain ⟨r,hr⟩ := d.location
  have ho := trial_optimal a b c d hr
  refine ⟨_,_,_,extra_prefix a b c d hr ho,?_,extra_width a b c d hr ho⟩
  rw [← a.t_eq]
  exact unitInterval.symm_lt_comm.mp (d.high hr)

omit c d hr in
theorem no_large_gap : q f-t f ≤ 0.08 := by
  by_contra! hd
  have hb : 0 < bCut f := a.active.bpos
  have hex : ∀ n : ℕ, ∃ l p h, Prefix f g h l p ∧ (l:ℝ)<t f ∧ (n:ℝ)*bCut f ≤ (l:ℝ) := by
    intro n
    induction n with
    | zero => exact ⟨_,_,_,Base.initial a,a.low,by rw [Nat.cast_zero,zero_mul];exact hb.le⟩
    | succ n ih =>
      obtain ⟨_,_,_,c,hl,hn⟩ := ih
      obtain ⟨_,_,_,c',hl',he⟩ := push a b c hd hl
      refine ⟨_,_,_,c',hl',?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [he,hn]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/bCut f)
  obtain ⟨l,_,_,_,_,hl⟩ := hex n
  exact ((div_lt_iff₀ hb).mp hn).not_ge (hl.trans l.2.2)

#print axioms trial_optimal
#print axioms no_large_gap
end Colouring.Continuum.Large
