module

public import SharpSpikeTrace
public import SharpSpikeScale
public import GapSpike

@[expose] public section


/-! A05. A witness in the first three fifths of the low band incurs
the strictly smaller comparison cost. Both choices of the cubic term
come from the location of the actual crossing relative to the left limit. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Hessian Intermediate
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

private theorem late_crossing {W : I} (c : Crossing f W) {p : ℝ} (hp : p*(q f-t f)=(W:ℝ)-t f) :
    ∃ r : ℝ, (r=1 ∨ (r=0 ∧ cubic f (lowerCut (flipOuter f)) W=0)) ∧
      0 ≤ r ∧ r ≤ 1 ∧ (vm f/(q f-t f) < p → r=0) ∧
      spikeLength f ≤ (q f-t f)*(1-p*(1-r)) := by
  by_cases hx : vm f/(q f-t f) < p
  · have hm := (div_lt_iff₀ (sub_pos.mpr a.active.proj.less)).mp hx
    rw [hp] at hm
    obtain ⟨hl,hh⟩ := a.crossing_tail c hm
    exact ⟨0,Or.inr ⟨rfl,hh⟩,le_rfl,zero_le_one,fun _ => rfl,by linarith only [hp,hl]⟩
  exact ⟨1,Or.inl rfl,zero_le_one,le_rfl,fun h => (hx h).elim,by simpa using a.spike_gap⟩

theorem spike_decision {k l E : ℝ} (hk : Sharp.BinaryMinimum gamma k) (hd : 0.003 < q f-t f)
    (hl : 0 ≤ l) (hl' : l ≤ 0.6*t f) (hE : 0 ≤ E) (hev : E ≤ vm f)
    (heB : (t f-l)*E ≤ area (flipOuter f)) :
    (1-q f-l)*E+(q f-t f)*vm f < u f*(q f-t f)+area (flipOuter f)-area f := by
  by_contra! hfail
  have h := a.active.sel
  have d := a.active.proj.budgets h
  have top : u f*bCut f ≤ u f*(q f-t f)+area (flipOuter f)-area f := by
    have hh := nonneg_of_mul_nonneg_right ((qt h).2.2.2.2.2.trans a.top_charge) d.bpo
    linarith only [hh]
  have hb : u f*bCut f ≤ (1-t f)*vm f := by
    have hx : 0 ≤ 1-q f := by linarith only [a.trim.2.1]
    linarith only [hfail,top,mul_nonneg hl hE,mul_le_mul_of_nonneg_left hev hx]
  have he : u f*(q f-t f)-u f*E-(q f-t f)*vm f ≤ area f := by
    linarith only [hfail,heB,congrArg (·*E) d.sum]
  have base : Sharp.Spike (t f) (bCut f) (t f+bCut f) (q f-bCut f) (u f) (area f)
      (area (flipOuter f)) (hessianCost f) (q f-t f) (spikeLength f) (vm f) :=
    ⟨a.budget (spikeLength_nonneg f) a.spike_gap a.spike_mark,rfl,by ring,a.trim.1,d.bpo,
      d.Ap,d.Bp,a.reverse_area,top,vm_nonneg h,(lt_min_iff.mp a.vm_cap).1,
      (lt_min_iff.mp a.vm_cap).2,a.vm_bound,a.spike_area,hb,
      by linarith only [he,mul_le_mul_of_nonneg_left hev d.up.le]⟩
  obtain ⟨W,c⟩ := Intermediate.crossing h
  let p := ((W:ℝ)-t f)/(q f-t f)
  have hp : p*(q f-t f)=(W:ℝ)-t f := div_mul_cancel₀ _ (sub_pos.mpr d.order).ne'
  obtain ⟨r,hr,hr₀,hr₁,htest,hL⟩ := a.late_crossing c hp
  have hp₀ : 0 ≤ p := div_nonneg (sub_nonneg.mpr (show t f ≤ (W:ℝ) from c.lo))
    (sub_nonneg.mpr d.order.le)
  have hp₁ : p ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr d.order)
    rw [hp,one_mul]
    linarith only [show (W:ℝ) ≤ q f from c.hi]
  have hβ : 0.4*t f*E ≤ area (flipOuter f) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hl'] : 0.4*t f ≤ t f-l) hE).trans heB
  refine base.exclude hk.bounds.1 hk.bounds.2 hd (by linarith only [a.midpoint_le hk])
    ((attained h hk).trans a.spike_total) hE hev hβ he hp₀ hp₁ hr₀ hr₁ htest hL ?_
  have hq : q f < 0.38 := by linarith only [base.q_upper]
  have hc := a.crossing_cost hk c (by linarith only [base.t_lower]) hq base.D_cap hr
  dsimp only at hc
  rw [max_eq_right (by linarith only [d.sum,base.t_lower] : u f+(q f-t f)-t f ≤ 0),
    zero_mul,zero_mul,add_zero] at hc
  rw [hp,show t f+(q f-t f)=q f by ring, show t f+((W:ℝ)-t f)=W by ring]
  exact hc

#print axioms spike_decision
end Colouring.Continuum.Endpoint
