module

public import LowSwap

@[expose] public section


/-! P12. On two neighboring windows, at most one exact low
rank needs to be sampled. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow
open Terminal
variable {f : Rule} {s : I} (h : FlatLow f s) {i x b y : I}
include h

lemma double {i' x' : I} (hx : x < s) (hx' : x' < s)
    (hp : 0 < x) (hp' : 0 < x') (hi : 0 < i) (hi' : 0 < i')
    (hs : i < s) (hs' : i' < s) (hy : y ≠ lowerCut f) :
    f (x,i,y) = f (x',i',y) := by
  rcases hy.lt_or_gt with l|l
  · rw [h.low_bit hx hi l,h.low_bit hx' hi' l]
  · rw [h.low_full hp hs l,h.low_full hp' hs' l]

lemma first (hi : 0 < i) (hs : i < s) (hx : x < s) (hb : 0 < b) (hy : y ≠ lowerCut f) :
    test f s i (x,b,y) = f (i,b,y) := by
  change f (plug s i x,plug s i b,plug s i y) = _
  rw [show plug s i x = i from ite_eq_left ⟨hs,hx⟩]
  by_cases k : y < s
  · rw [show plug s i y = i from ite_eq_left ⟨hs,k⟩,h.low_bit hs hb (k.trans_le h.leL)]
    exact h.low_bit hs (by unfold plug; split <;> assumption) (hs.trans_le h.leL)
  rw [show plug s i y = y from ite_eq_right (fun e => k e.2)]
  by_cases l : b < s
  · rw [show plug s i b = i from ite_eq_left ⟨hs,l⟩]
    exact h.double hs hs hi hi hi hb hs l hy
  rw [show plug s i b = b from ite_eq_right (fun e => l e.2)]

lemma center (hi : 0 < i) (hs : i < s) (hb : b < s) (hb₀ : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hn : y ≠ lowerCut f) (hn' : x ≠ lowerCut (flipOuter f)) :
    test f s i (x,b,y) = f (x,i,y) := by
  by_cases k : x < s
  · rw [h.first hi hs k hb₀ hn]
    exact h.double hs k hi hx hb₀ hi hb hs hn
  by_cases l : y < s
  · exact (h.flip.first hi hs l hb₀ hn').trans
      (h.flip.double hs l hi hy hb₀ hi hb hs hn')
  simp [test,plug,k,l,hb,hs]

lemma pair_at {a c d : I} {j : I} (hi : 0 < i) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : b ≠ lowerCut (flipOuter f))
    (ha' : a ≠ lowerCut (flipOuter f)) (hc' : c ≠ lowerCut f)
    (hd' : d ≠ lowerCut f) (ht : lowerCut (flipOuter f) ≤ lowerCut f) (hv : b < 1) :
    pair (test f s i) (a,b,c,d) = pair f (route (choose (lowerCut f) s) (i,j,a,b,c,d)).2.2 := by
  dsimp only [pair,route,choose]
  by_cases l : i < s
  · rw [ite_eq_left l]
    by_cases k : b < s
    · rw [ite_eq_left k,h.center hi l k hb ha hc hc' ha',h.first hi l k hc hd']
      rfl
    rw [ite_eq_right k]
    by_cases r : c < s
    · rw [ite_eq_left r,h.center hi l r hc hb hd hd' he]
      exact Prod.ext (h.flip.first hi l r hb ha') rfl
    rw [ite_eq_right r]
    have X : plug s i b = b := ite_eq_right fun e => k e.2
    have Y : plug s i c = c := ite_eq_right fun e => r e.2
    change (f (plug s i a,plug s i b,plug s i c), f (plug s i b,plug s i c,plug s i d)) = _
    rw [X,Y]
    by_cases h₁ : lowerCut f < c ∧ a < s
    · rw [ite_eq_left h₁,show plug s i a = i from ite_eq_left ⟨l,h₁.2⟩]
      change (_,_) = (f (i,b,c),f (b,c,d))
      by_cases h₂ : d < s
      · have z (x : I) (hₓ : 0 < x) (hz : x < s) : f (b,c,x) = false := by
          apply Bool.eq_false_iff.mpr
          intro h'
          have hh := (threshold_of_bit (flipOuter_alt h.alt)
            (show flipOuter f (x,c,b) = true from h')).trans (threshold_le_upperTrace _ _ hv)
          exact h₁.1.not_ge ((hh.trans_eq (h.flip.trace hₓ hz)).trans ht)
        rw [show plug s i d = i from ite_eq_left ⟨l,h₂⟩,z i hi l,z d hd h₂]
      rw [show plug s i d = d from ite_eq_right fun e => h₂ e.2]
    rw [ite_eq_right h₁]
    have z : f (plug s i a,b,c) = f (a,b,c) := by
      by_cases h₂ : a < s
      · have hx : c < lowerCut f := hc'.lt_or_gt.resolve_right (fun h₃ => h₁ ⟨h₃,h₂⟩)
        rw [show plug s i a = i from ite_eq_left ⟨l,h₂⟩,h.low_bit l hb hx,h.low_bit h₂ hb hx]
      rw [show plug s i a = a from ite_eq_right fun e => h₂ e.2]
    rw [z]
    by_cases h₂ : d < s
    · rw [ite_eq_left h₂,show plug s i d = i from ite_eq_left ⟨l,h₂⟩]; rfl
    rw [ite_eq_right h₂,show plug s i d = d from ite_eq_right fun e => h₂ e.2]; rfl
  rw [ite_eq_right l]
  simp [test,plug,l,perm]

end Colouring.Continuum.FlatLow
