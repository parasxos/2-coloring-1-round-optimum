module

public import StrictMatchingFactor

@[expose] public section

/-!
The large-p and large-d regimes have a positive shell comparison alone.
-/
namespace Colouring.Matching
noncomputable section

variable {p d H r y ρ : ℝ}

theorem big (h : Inputs p d H r y ρ) (hp : 2.90 ≤ p) {δ g : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ d) (hg : g ≤ poly p H y δ 0) :
    F p ρ + g*d^2/32 - B d ≤ Shell p d H r y ρ := by
  have hw : C d ≤ W p d H :=
    (cBound h).trans (wBound h (by norm_num) hp (by norm_num))
  have u := blended h hδ hd (by norm_num : (0:ℝ) ≤ 2/5)
  linarith only [u,mul_nonneg h.rl (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left hg (sq_nonneg d)]

theorem far (h : Inputs p d H r y ρ) (hp : 2.90 ≤ p) (hd : 0.42 ≤ d) :
    0 < Shell p d H r y ρ := by
  have eg : 1.54 ≤ poly p H y 0.42 0 :=
    gBound (v := 1.68) h (by norm_num) hp (by norm_num) (by norm_num) (by norm_num)
  have e := big h hp (by norm_num) hd eg
  linarith only [e,(bBounds h).2.2.1 hd,fNonneg h,
    pow_pos (by linarith : 0 < d) 2]

theorem high (h : Inputs p d H r y ρ) (hp : 10/3 ≤ p) : 0 < Shell p d H r y ρ := by
  have eg : 1.62 ≤ poly p H y 0.30 0 :=
    gBound (v := 1.81) h (by norm_num) hp (by norm_num) (by norm_num) (by norm_num)
  have e := big h (by linarith) (by norm_num) h.dl eg
  rcases le_total d 0.50 with hd|hd
  · linarith only [e,(bBounds h).1,fHigh h hp,
      pow_le_pow_left₀ (by linarith [h.dl] : 0 ≤ d) hd 2]
  · linarith only [e,(bBounds h).2.2.2 hd,fNonneg h,
      pow_pos (by linarith : 0 < d) 2]

#print axioms high
#print axioms far
end
end Colouring.Matching
