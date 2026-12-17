module

public import StrictCrossScalar
public import LargeSum

@[expose] public section


/-! R04. Allow an overshooting final strip and charge the retained part at the matching interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


def gain (v d x : ℝ) := x^2*(v*d/2-v*x/3)

lemma bonus {l t v d e r y : ℝ} (hl : 0≤l) (hr : 0≤r) (ht : t=l+r)
    (hu : 0<v) (hd : 0≤d) (hd' : d≤0.36*t) :
    l*e*(v*d/2-v*e/3) + gain v d (r+y) - gain v d y ≤ 0.195*t*v*d^2 := by
  have hp := mul_nonneg (mul_nonneg hl hu.le) (sq_nonneg (4*e-3*d))
  have hs := mul_nonneg (mul_nonneg hr hu.le) (sq_nonneg (2*y-d+r))
  have hx := mul_nonneg (mul_nonneg (add_nonneg hr hd) hu.le) (sq_nonneg (2*r-d))
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') hu.le) (sq_nonneg d)
  rw [ht] at he ⊢
  unfold gain
  linarith only [hp,hs,hx,he]

include a b c
theorem no_cross (hd : q g - t g ≤ 0.08) (ha : area f = 0)
    (hl : (l:ℝ)≤t g) {y : ℝ}
    (hs : score g g (σ l) ≤ (3+Sharp.κ₀)/8*(1-2*t g)^4 +
      (prim f g (σ l)-prim f g (edge g)) +
      gain (u g) (q g-t g) (t g-l+y) - gain (u g) (q g-t g) y) : False := by
  have hu := pure_total a b c
  rw [baseline_integral f g (σ l).2.2,show ((1:I):ℝ)=1 from rfl,ha,sub_zero] at hu
  have he := matching_id g f
  have hh := Large.lower a b c
  rw [ha] at he hh
  have ht : 0.251<t g := by rw [a.t_eq];exact a.trim.1
  have h₀ := bonus (e:=bCut f) (y:=y) l.2.1 (sub_nonneg.mpr hl)
    (show t g=(l:ℝ)+(t g-l) by ring) (upos a.term.sel)
    (sub_nonneg.mpr (show t g≤q g from a.term.sel.orient))
    (show q g-t g≤0.36*t g by linarith only [ht,hd])
  linarith only [h₀,he,hu,hs,hh,physical a]

#print axioms no_cross

end Colouring.Continuum.CrossStrip
