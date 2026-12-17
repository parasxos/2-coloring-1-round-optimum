module

public import StrictLargeSlab

@[expose] public section


/-! A12. Total charge of every block in any uniform prefix, without an integer grid hypothesis. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable {d : I} (c : Prefix f g h l p)
include c
lemma unchanged : score g h (σ l) = score g g (σ l) := by
  have he : piece g h (σ l) =ᵐ[volume] piece g g (σ l) := by
    filter_upwards [c.residual] with v hv
    by_cases hm : v∈hcube (tailSet g (σ l))
    · have hh : h v = g v := hv hm.1.2 hm.2.1.2 hm.2.2.2
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,hh]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  obtain ⟨hm,hj⟩ := stats_congr he
  rw [score,score,hm,hj]

include a b
lemma from_boundary (n : ℕ) (hd : σ l ≤ d) (he : Boundary p l d)
    (hn : 1-(d:ℝ) ≤ n*bCut f) :
    score g h 1 = score g h d + (1-(d:ℝ))*bCut f*
      ((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*bCut f/3) +
      (prim f g 1 - prim f g d) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp
  | succ n ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with h|h
    · rw [h];simp
    obtain ⟨r,k,hk⟩ := next_block c.blocks hd he h
    have hu := slab_score a b c k
    rw [hk] at hu
    push_cast at hn
    rw [ih (hd.trans k.span.le) k.next (by linarith only [hn,hk]),eq_add_of_sub_eq hu]
    rw [show (r:ℝ) = bCut f+d from eq_add_of_sub_eq hk]
    ring

theorem pure_total :
    score g h 1 = score g g (σ l) + (l:ℝ)*bCut f*
      ((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*bCut f/3) +
      ∫ w in Ioo (σ l) 1, baseline f g w := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((l:ℝ)/bCut f)
  have he : Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  have hl : 1-(σ l:ℝ) = l := by simp
  rw [from_boundary a b c n le_rfl he (by rw [hl]; exact ((div_lt_iff₀ a.active.bpos).mp hn).le),
    unchanged c,hl,baseline_integral f g (σ l).2.2]
  rfl

#print axioms pure_total

end Colouring.Continuum.Large
