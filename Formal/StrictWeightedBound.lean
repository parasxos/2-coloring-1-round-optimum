module

public import StrictWeightedSections
public import StrictPairedSupport

@[expose] public section


/-! W07. Restrict the actual unrestricted optimizer, preserving the optimum coefficient. -/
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

include a c
lemma smaller_mass (d:Regime g h l) : volume.real (smaller g l)=price g := by
  have hm : volume.real (initial g l) = cRank g l := H_mass d.phase.pos.le d.phase.size
  rw [smaller,measureReal_sdiff (H_J ..) (H_meas ..),hm,massIoo (child_gap a c.blocks).1.le]
  change Strip.L g l-cRank g l=price g
  rw [height_id]
  unfold cRank price
  ring

theorem smaller_bound (d:Regime g h l) :
    value h (smaller g l) (price g)≤((3+Sharp.κ₀)/8)*price g^4 := by
  let S := smaller g l
  let R := event g ∩ hcube S
  have hs : MeasurableSet S := smaller_meas ..
  have hr : MeasurableSet R := (event_meas a.flat.meas).inter (hs.prod (hs.prod hs))
  have he : (event h)ᶜ ∩ hcube S=ᵐ[volume] hcube S \ R := by
    filter_upwards [c.blocks.residual] with v hv
    change v ∈ (event h)ᶜ ∩ hcube S ↔ v ∈ hcube S ∧ v ∉ event g ∩ hcube S
    by_cases hw:v∈hcube S
    · simp [event,hw,hv hw.1.1.2 hw.2.1.1.2 hw.2.2.1.2]
    simp [hw]
  obtain ⟨hm,hj⟩ := interval_flip hs hr (show R ⊆ hcube S from inter_subset_right)
  obtain ⟨ha,hb⟩ := stats_congr he
  obtain ⟨hu,hv⟩ := event_count c.blocks.meas hs
  have hp := OneFlat.band_support a.term.sel S
  have hw : volume.real S=price g := smaller_mass a c d
  rw [hw] at hp hm hj
  change value h S (price g) ≤ _
  erw [value,←hu,←hv,ha,hb,hm,hj]
  exact le_trans (le_of_eq (by change _ = _ * Tree.M R - Tree.J R; ring)) hp

#print axioms smaller_bound


end Colouring.Continuum.Residual.Arms
