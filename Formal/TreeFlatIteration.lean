module

public import TreeFlatRows
public import TreeFlatFinal
public import StrictCrossStop
public import StrictFlatLayer
public import SharpLargeExclusion

@[expose] public section


/-! A14 through A16. Continue equal strips while the height exceeds the
shorter cutoff. The terminal prefix is strictly below the smaller cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Strip

variable {f g : Rule} {e X s m : I}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))

include a b
theorem area_zero : area f = 0 := by
  have hd : q g - t g ≤ 0.08 := by rw [a.q_eq,a.t_eq];exact Large.no_large_gap a b
  by_contra hn
  have hb : 0 < bCut f := a.active.bpos
  have hex : ∀ n : ℕ, ∃ l p h, Prefix f g h l p ∧ (l:ℝ)<t g ∧ (n:ℝ)*bCut f ≤ (l:ℝ) := by
    intro n
    induction n with
    | zero =>
      exact ⟨_,_,_,Base.initial a,a.low.trans_eq a.t_eq.symm,
        by rw [Nat.cast_zero,zero_mul];exact hb.le⟩
    | succ n ih =>
      obtain ⟨l,p,h,c,hl,h₁⟩ := ih
      have hw : (l:ℝ) < t g-max (q g-t g) (u g/8+2*(q g-t g)/5) :=
        lt_of_not_ge fun h => hn (prefix_zero a b c hd h hl)
      have hr := Large.rows_zero a b c hd hw
      have hs : (l:ℝ)+(q g-t g)<t g :=
        (add_le_add_right (le_max_left _ _) _).trans_lt (lt_sub_iff_add_lt.mp hw)
      obtain ⟨β,d⟩ := layer a b c hs (CrossStrip.tail a hl hr)
      have he := CrossStrip.spacing a c d
      refine ⟨_,_,_,d.extend c a he,d.low.trans_eq (end_cut a b),?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [he,h₁]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/bCut f)
  obtain ⟨l,_,_,_,_,hl⟩ := hex n
  exact ((div_lt_iff₀ hb).mp hn).not_ge (hl.trans l.2.2)

#print axioms area_zero
end Colouring.Continuum.OneFlat
