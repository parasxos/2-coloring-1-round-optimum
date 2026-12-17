module

public import StrictPairedMass

@[expose] public section


/-! A15. Subtract the paired residual bound from the full optimum using the exact prefix charge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


def lowTerm (t q A l : ℝ) :=
  (t-l)^2*((q-l)*(1-l-q)-A) + (1-2*l)^2*(t-l)*(1-l-t) + (t-l)*(1-l-t)^3

include a b
lemma paired_residual (hl : (l:ℝ)<t g) :
    lowTerm (t g) (q g) (area f) l + score g g (σ l) ≤
      ((3+Sharp.κ₀)/8)*(1-2*(l:ℝ))^4 := by
  have hh := band_support a.term.sel (S g l)
  have he := R_flip a hl
  obtain ⟨hm,hj⟩ := stats_congr (triple_count a b hl)
  rw [hm,hj,S_size a hl,hit_mass a hl,product_mass a hl,A_mass a b hl,B_mass a hl] at hh
  unfold lowTerm
  linarith only [hh,he]

include c
lemma paired_full :
    (3+Sharp.κ₀)/8 =
    lowTerm (t g) (q g) (area f) 0 + score g g (σ l) +
    (l:ℝ)*bCut f*((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*bCut f/3) +
    (prim f g 1-prim f g (1-(l:ℝ))) := by
  have he := Large.lower a b c
  rw [pure_total a b c,baseline_integral f g (σ l).2.2,unitInterval.coe_symm_eq,show ((1:I):ℝ)=1 from rfl] at he
  rw [he]
  unfold lowTerm ZPlateau.u
  ring

omit c in
lemma paired_kappa : Sharp.κ₀ = (t g+bCut f)*(ZPlateau.u g*(q g-bCut f)-area f) := by
  rw [a.t_eq,a.q_eq,a.u_eq]
  exact kappa a b

def residual (t q A l K : ℝ) := lowTerm t q A l - ((3+K)/8)*(1-2*l)^4

lemma paired_signed (hl : (l:ℝ)<t g) :
    residual (t g) (q g) (area f) l Sharp.κ₀ - residual (t g) (q g) (area f) 0 Sharp.κ₀ -
      ((l:ℝ)*bCut f*((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*bCut f/3) +
        (prim f g 1-prim f g (1-(l:ℝ)))) ≤ 0 := by
  unfold residual
  linarith only [paired_full a b c,paired_residual a b hl]

#print axioms paired_signed

end Colouring.Continuum.OneFlat
