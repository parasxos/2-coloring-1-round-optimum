module

public import StrictIntervalLow

@[expose] public section


/-! R11. Sum the exact mass increments by a cubic primitive on equal strips. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Removal
include a b
lemma missing_retained (c : Prefix f g h l p) :
    Tree.M (retained (event g) (small g))=Tree.M (retained (event h) (small g)) := by
  let G := retained (event g) (small g)
  let H := retained (event h) (small g)
  have mg : MeasurableSet G :=
    (event_meas a.flat.meas).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have mh : MeasurableSet H :=
    (event_meas c.meas).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have he := measureReal_congr (preserved_low a b c).1
  have sg : G ⊆ event g := inter_subset_left
  have sh : H ⊆ event h := inter_subset_left
  rw [measureReal_sdiff sg mg,measureReal_sdiff sh mh] at he
  change Tree.M (event g) - Tree.M G = Tree.M (event h) - Tree.M H at he
  rw [same_mean a b c] at he
  exact sub_right_inj.mp he

include c
lemma total_mass :
    Tree.M (event g) = (1-u g*t g*q g+u g*bCut f*(Large.gap g-bCut f))/2 := by
  have he := OneFlat.top_score a b
  rw [← a.q_eq,← a.t_eq,← a.u_eq,c.pure,H,a.term.sel.score] at he
  have hk := OneFlat.paired_kappa a b
  rw [c.pure,Sharp.κ₀] at hk
  unfold Large.gap
  change mean g = _
  linarith only [hk,he]

lemma outside_mass :
    Tree.M (piece g h 1) = (1-t g)^3-
      ((1-u g*t g*q g+u g*bCut f*(Large.gap g-bCut f))/2-t g*(1-t g*q g)-t g*Large.gap g*(1-q g)) := by
  rw [top_piece g h c.blocks.meas,← missing_retained a b c.blocks]
  have he := low_classes a b
  rw [total_mass a b c,c.pure] at he
  unfold Large.gap at *
  linarith only [he]

variable {d:I}
lemma masses_from (n' : ℕ) (hd : σ l ≤ d) (he : Boundary p l d)
    (hn : 1-(d:ℝ) ≤ n'*bCut f) :
    Tree.M (piece g h 1) = Tree.M (piece g h d) +
      (imass (Large.gap g) (bCut f) (1-t g) - imass (Large.gap g) (bCut f) ((d:ℝ)-t g)) := by
  induction n' generalizing d with
  | zero =>
    have hd' : d = 1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp
  | succ n ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with h'|h'
    · rw [h'];simp
    obtain ⟨r,k,hk⟩ := next_block c.blocks.blocks hd he h'
    have hu := single_mass a b c.blocks k
    rw [hk,c.pure] at hu
    push_cast at hn
    rw [ih (hd.trans k.span.le) k.next (by linarith only [hn,hk]),eq_add_of_sub_eq hu]
    rw [show (r:ℝ) = bCut f+d from eq_add_of_sub_eq hk]
    unfold imass Large.gap
    ring

theorem interval_mass :
    Tree.M (piece g g (σ l)) = ivol (q g) (t g) (u g) (bCut f) (l:ℝ) := by
  have he : piece g h (σ l) =ᵐ[volume] piece g g (σ l) := by
    filter_upwards [c.blocks.residual] with v hv
    by_cases hm : v∈hcube (tailSet g (σ l))
    · have hh : h v = g v := hv hm.1.2 hm.2.1.2 hm.2.2.2
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,hh]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  have h₀ : Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  have hj := masses_from a b c n le_rfl h₀ (by simp [c.depth])
  rw [outside_mass a b c,(stats_congr he).1,unitInterval.coe_symm_eq,
    show 1-(l:ℝ)-t g=1-t g-l by ring] at hj
  unfold ivol
  unfold Large.gap at hj
  linarith only [hj]

#print axioms interval_mass


end Colouring.Continuum.Residual
