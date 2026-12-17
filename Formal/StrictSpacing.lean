module

public import StrictRedivide

@[expose] public section


/-! R11. Compare the original partition with both adjacent integer partition sizes. -/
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


include a b c
lemma trial_gain {N:ℕ} (hN:0<(N:ℝ)) {z:ℝ} (hz:(N:ℝ)*z=(l:ℝ)) :
    (z-bCut f)*(3*Large.gap g-2*(z+bCut f)) ≤ 0 := by
  let c₀ := Base.initial a
  obtain ⟨r,hr,hv⟩ := c₀.blocks.last
  have hr' : r=1 := Subtype.ext (show (r:ℝ)=1 by
    rw [hr,show (bRank f:ℝ)=bCut f from rfl]; ring)
  subst r
  have hl : (0:ℝ)<l := by
    rw [c.depth]
    have hn : (0:ℝ)<n := by exact_mod_cast lt_of_lt_of_le (by decide : 0<3) c.count
    exact mul_pos hn a.active.bpos
  have hz' : 0<z := pos_of_mul_pos_right (hl.trans_eq hz.symm) hN.le
  have hc : edge g≤σ l := show (edge g:ℝ) ≤ σ l from sub_nonneg.mp c.pos.le
  obtain ⟨k,hk,hm,_,hs⟩ := redivide a b hc N (r:=1) hz' (by rw [hz];simp)
  have he := top_comparison a b c₀ hr hv hk hm
  have h₀ : score g g 1 = score g h 1 := by linarith only [lower a b c₀,lower a b c.blocks]
  rw [h₀,pure_total a b c.blocks,baseline_integral f g (σ l).2.2,hs,c.pure,
      show (N:ℝ)*z^2=(l:ℝ)*z by rw [← hz]; ring] at he
  apply nonpos_of_mul_nonpos_right _ (mul_pos hl (upos a.term.sel))
  unfold Large.gap
  linarith only [he]

theorem spacing :
    ((3:ℝ)*((n:ℝ)-1))*Large.gap g ≤ (2*(2*(n:ℝ)-1))*bCut f ∧
    (2*(2*(n:ℝ)+1))*bCut f ≤ (3*((n:ℝ)+1))*Large.gap g := by
  have hn : (3:ℝ)≤n := by exact_mod_cast c.count
  have hm : 0<(n:ℝ)-1 := by linarith
  have hp : 0<(n:ℝ)+1 := by linarith
  constructor
  · let z := (l:ℝ)/((n:ℝ)-1)
    have hz : ((n:ℝ)-1)*z=(l:ℝ) := mul_div_cancel₀ _ hm.ne'
    have hn' : 1≤n := (show 1≤3 by decide).trans c.count
    have hc : (((n-1:ℕ):ℝ))=(n:ℝ)-1 := by rw [Nat.cast_sub hn',Nat.cast_one]
    have he := trial_gain a b c (N:=n-1) (hm.trans_eq hc.symm) (z:=z) (by rwa [hc])
    have h₁ : 0<z-bCut f := by
      apply pos_of_mul_pos_right _ hm.le
      linarith only [hz,c.depth,a.active.bpos]
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hm.le (nonpos_of_mul_nonpos_right he h₁)
    linarith only [h₂,hz,c.depth]
  let z := (l:ℝ)/((n:ℝ)+1)
  have hz : ((n:ℝ)+1)*z=(l:ℝ) := mul_div_cancel₀ _ hp.ne'
  have he := trial_gain a b c (N:=n+1) (by simpa using hp) (z:=z) (by simpa using hz)
  have h₁ : z-bCut f<0 := by
    apply neg_of_mul_neg_right _ hp.le
    linarith only [hz,c.depth,a.active.bpos]
  have h₂ : 0≤3*Large.gap g-2*(z+bCut f) := by
    by_contra! h
    exact he.not_gt (mul_pos_of_neg_of_neg h₁ h)
  linarith only [mul_nonneg hp.le h₂,hz,c.depth]

#print axioms spacing


end Colouring.Continuum.Residual
