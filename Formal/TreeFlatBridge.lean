module

public import StrictFlatPair
public import TreeFlatScalar
public import TreeLargePair
public import StrictOneFlatInitial

@[expose] public section


/-! A16. The true two-block comparison suffices. A comparison with
n−1 or n+1 equal pieces is not used. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Strip PrefixBound

variable {f g h : Rule} {e X s m l : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

include a b c
theorem zero_from_deletion (hd : q g-t g ≤ 0.08)
    (hl : t g-max (q g-t g) (u g/8+2*(q g-t g)/5) ≤ (l:ℝ)) (hl' : (l:ℝ)<t g)
    (hdel : let w := (q g+t g)/2
            let D := q g-t g
            let E := area f/u g
            let C := 3-4*(l:ℝ)+2*(l:ℝ)^2
            w-l/3-C*w^2+C*(bCut f-D/2)^2+bCut f/(l:ℝ)*(D/2-2*bCut f/3)+
              E*(C*(t g+bCut f)-1/2-bCut f/(2*(l:ℝ))) ≤ 0) : area f=0 := by
  have v := a.active.proj.budgets a.active.sel
  have h₀ : 0.29 ≤ (q g+t g)/2 := by rw [a.q_eq,a.t_eq];linarith only [v.low]
  have h₁ : (q g+t g)/2 ≤ 0.373 := by rw [a.q_eq,a.t_eq];linarith only [v.high]
  have he : bCut f+area f/u g ≤ q g-t g := by
    rw [a.u_eq,a.q_eq,a.t_eq]
    linarith only [effective_width a b]
  have hp := upos a.term.sel
  have hE := div_nonneg v.Ap hp.le
  have hm : q g-t g-2*bCut f ≤ area f/u g := by
    rcases c.width_cases a with h|h
    · have hmax : max (q g-t g) (u g/8+2*(q g-t g)/5) ≤ 0.085 :=
        max_le (by linarith only [hd]) (by unfold u;linarith only [h₀,hd])
      linarith only [h,hmax,hl,h₀,hd,he,hE]
    rw [a.q_eq,a.t_eq,a.u_eq,le_div_iff₀ v.up,mul_comm]
    linarith only [h.2,zero b]
  by_contra hn
  obtain ⟨Y,hy,hy',hs⟩ := active_pair a b c (by linarith only [hd,h₁])
    (lt_of_le_of_ne v.Ap (Ne.symm hn))
  apply excluded rfl rfl h₀ h₁ hd hl hl'.le v.bpo.le hE he hm _ hy hy' hs
  unfold PrefixBound.base PrefixBound.extra PrefixBound.slope PrefixBound.C
  dsimp only at hdel
  linarith only [hdel]

#print axioms zero_from_deletion
end Colouring.Continuum.OneFlat
