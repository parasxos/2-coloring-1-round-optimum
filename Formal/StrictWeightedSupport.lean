module

public import StrictWeightedPins

@[expose] public section


/-! W06. A positive pinned interval supplies nonzero selected rows below the cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open Strip
variable {f:Rule} {r:I}

theorem support_of_pinned (ha:Alternating f) (hr:0<r) (hp:Pinned f r) :
    ∀ᵐ i, i<lowerCut f → 0<Action.row (selected f) i := by
  unfold Pinned at hp
  rw [Measure.volume_eq_prod] at hp
  obtain ⟨x,hx,hx',he⟩ := choose_rank hr (Measure.ae_ae_of_ae_prod hp)
  filter_upwards [ae_fwd he] with i hi h
  obtain ⟨y,hy⟩ := lt_iSup_iff.mp (h.trans_le (lowerCut_le_upperTrace f hx))
  obtain ⟨hy',hy''⟩ := lt_iSup_iff.mp hy
  have hw : Ioi y ≤ᵐ[volume] {z|(i,z)∈selected f} := by
    filter_upwards [hi] with z hz hz'
    exact hz hx' (bit_of_lt ha (hy''.trans_le
      (threshold_mono ha (show (x,y) ≤ (x,z) from ⟨le_rfl,le_of_lt hz'⟩))))
  refine lt_of_lt_of_le ?_ (len_ae hw)
  rw [ResetData.length]
  exact sub_pos.mpr hy'

#print axioms support_of_pinned
end Colouring.Continuum.WeightedLayer
