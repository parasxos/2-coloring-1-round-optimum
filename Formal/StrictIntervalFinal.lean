module

public import StrictIntervalMass

@[expose] public section


/-! R11. Reprice the retained interval at its actual mass, invoking unrestricted optimality on the full restriction. -/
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


open OneFlat
include a b c
theorem interval : intervalGap (q g) (t g) (u g) (bCut f) (l:ℝ) Sharp.κ₀ ≤ 0 := by
  have he : piece g g (σ l) = hcube (OneFlat.P g l) \ R₀ g l := by
    ext v
    change v ∉ event g ∧ v ∈ hcube (OneFlat.P g l) ↔
      v ∈ hcube (OneFlat.P g l) ∧ v ∉ event g ∩ hcube (OneFlat.P g l)
    rw [mem_inter_iff]
    tauto
  obtain ⟨hm,hj⟩ := interval_flip (measP g l) (measR a.flat.meas l)
    (show R₀ g l ⊆ hcube (OneFlat.P g l) from inter_subset_right)
  have hc : edge g<σ l := show (edge g:ℝ) < σ l from sub_pos.mp c.pos
  have hh : (l:ℝ)<t g := unitInterval.symm_lt_symm.mp hc
  have hp := band_support a.term.sel (OneFlat.P g l)
  have hv : volume.real (OneFlat.P g l)=1-t g-l := by rw [P_size a hh];ring
  rw [hv] at hp hm hj
  rw [intervalGap,← interval_score a b c,← interval_mass a b c,score,he,hm,hj]
  exact sub_nonpos.mpr (le_trans (le_of_eq (by change _ = _ * Tree.M (R₀ g l) - Tree.J (R₀ g l); ring)) hp)

#print axioms interval


end Colouring.Continuum.Residual
