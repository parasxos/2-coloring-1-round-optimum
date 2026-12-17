module

public import LargeDiff
public import StrictLargeTotal
public import TreeLargeComparison

@[expose] public section


/-! A12. Enlarging the final block gives a lower bound for the
integrated excess on every interval ending at the residual boundary. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

include c
lemma trial_unchanged (hd : d ≤ σ l) (r : I) : score g (trial g h d r) d = score g g d := by
  have he : piece g (trial g h d r) d =ᵐ[volume] piece g g d := by
    filter_upwards [c.residual] with v hv
    by_cases hm : v ∈ cell g d
    · have hh : h v = g v :=
        hv (hm.1.2.trans_le hd) (hm.2.1.2.trans_le hd) (hm.2.2.2.trans_le hd)
      have ht : trial g h d r v = g v := by
        simp [trial,show v ∉ ringSet g d r from fun e => e.2 hm,hh]
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,ht]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  obtain ⟨hm,hj⟩ := stats_congr he
  rw [score,score,hm,hj]

def excess (f g : Rule) (x : ℝ) :=
  x^2*((u g*(q g-t g)-area f)/2-u g*x/3)

include a b
lemma integrated_gain (hd : edge g ≤ d) (hu : d < σ l) :
    excess f g (bCut f+((σ l:ℝ)-d)) - excess f g (bCut f) ≤
    ∫ w in Ioo d (σ l), actual g w - baseline f g w := by
  obtain ⟨r,hr,hv⟩ := c.blocks.last
  have he : (r:ℝ)-(σ l:ℝ)=bCut f := by rw [hr,unitInterval.coe_symm_eq];ring
  have hw : σ l < r := show (σ l:ℝ) < r from sub_pos.mp (a.active.bpos.trans_eq he.symm)
  have k : Slab p l (σ l) r := ⟨le_rfl,hw,
    Eventually.of_forall fun _ h h' => (h.not_gt h').elim,hv⟩
  have hi := trial_meas a.flat.alt c.meas d r
  have h₁ := top_comparison a b c hr hv hi (trial_support a b c hd r)
  have h₂ := slab_score a b c k
  have h₃ := slab_score_of a b hi hd (hu.trans hw) (trial_entry a b c hd r)
    (trial_single a hd (hu.trans hw) h)
  have ht := score_interval a.flat.meas
    (a.term.sel.orient.trans ((left_core a.term.sel).le.trans hd)) hu.le
  rw [unchanged c,he] at h₂
  rw [trial_unchanged c hu.le,show (r:ℝ)-d=bCut f+((σ l:ℝ)-d) by linarith only [he]] at h₃
  rw [integral_sub (actual_int a.flat.meas).integrableOn (baseline_int f g).integrableOn,
    baseline_integral f g hu.le]
  unfold excess
  linarith only [h₁,h₂,h₃,ht]

#print axioms integrated_gain
end Colouring.Continuum.Large
