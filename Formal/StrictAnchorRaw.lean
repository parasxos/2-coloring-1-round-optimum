module

public import StrictAnchorZero
public import SharpWeightedFinal
public import SharpChildAdjustment

@[expose] public section


/-! W00. The raw cap has room for a loss of one sixteenth of the residual scale. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Swap
def midpoint (g:Rule) (l:I) := height g l+Large.gap g/2
def pen (f g:Rule) (l:I) (X:ℝ) :=
  (u g)^2*Localize.coeff (1/u g) (z g) (Swap.y g l) (eCost f g) (K₀ g l/u g) (X/u g)

lemma chord_room {U H z β:ℝ} (hu:0<U)
    (hz:z≤0.068*U) (hb:0.35*U≤β) (hl:0.084*U≤H) (hr:H≤U/8) :
    U/16≤H*(β-H-z)/(β-H) := by
  rw [le_div_iff₀ (by linarith only [hb,hr,hu] : 0<β-H)]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hl) hu.le,sq_nonneg U,
    mul_nonneg (show 0≤H-U/16 by linarith only [hl,hu]) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hz (by linarith only [hl,hu] : 0≤H)]

include a b c
theorem midpoint_bounds :
    0.103*u g≤ midpoint g l ∧ midpoint g l≤0.127*u g ∧
    K₀ g l=u g+2*midpoint g l-β g l-α g l ∧
    u g/16<K₀ g l ∧ u g/16≤height g l ∧
    u g/16≤height g l*(β g l-height g l-Large.gap g)/(β g l-height g l) := by
  have he := bounds a b c
  have hu := upos a.term.sel
  have hw : 0<Large.gap g := a.active.bpos.trans c.width
  have hb : 0.103*u g≤ midpoint g l := by
    unfold midpoint
    linarith only [hu,he.central,hw]
  have hk : K₀ g l=u g+2*midpoint g l-β g l-α g l := by unfold K₀ Euler.rawK midpoint;ring
  have hc : Swap.mid g l*u g=midpoint g l := by unfold Swap.mid Swap.y z midpoint;field_simp
  refine ⟨hb,?_,hk,by linarith only [hk,hu,c.total,hb],by linarith only [he.height_min,hu],
    chord_room hu he.gap.le he.beta_min.le he.height_min.le c.slight.le⟩
  linarith only [hc,mul_le_mul_of_nonneg_right (Swap.parameters a b c).capH.le hu.le,hu]

lemma penalty_cap (x:ℝ) :
    pen f g l x+K₀ g l*x≤1.5*midpoint g l*u g+(midpoint g l)^2 := by
  have hu := upos a.term.sel
  have he := (Swap.parameters a b c).scaled_coeff hu (K₀ g l) x
  have hc : Swap.mid g l*u g=midpoint g l := by unfold Swap.mid Swap.y z midpoint;field_simp
  rw [hc] at he
  exact he.le

#print axioms midpoint_bounds
#print axioms penalty_cap


end Colouring.Continuum.Residual.Arms
