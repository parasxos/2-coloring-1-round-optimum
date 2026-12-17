module

public import TreeSegmentStable

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment
variable (d:Segment f r δ Q)
include d

omit d in
lemma no_full {x y z:I} (ha:Alternating f) (hx:x<1) (hz:z<1)
    (hy:lowerCut f<y) (hy':lowerCut (flipOuter f)<y) :
    (inDeg f (y,z):ℝ)≠1 ∧ (outDeg f (x,y):ℝ)≠1 :=
  ⟨fun h=>hy.not_ge ((le_lowerTrace_of_inDeg_one ha h).trans (lower_le_cut hz)),
    fun h=>hy'.not_ge ((le_lowerTrace_of_inDeg_one (flipOuter_alt ha) h).trans (lower_le_cut hx))⟩

lemma high_price {x i j:I} (hx:(x:ℝ)<plateauCut f)
    (hi:inverseTrace f x≤(r:ℝ)+topLength (flipOuter f))
    (he:resume f < i) (he':i<1) (hj:j<1) : 1-(r:ℝ) ≤ incident f (x,i,j) := by
  have he₁ := d.trace_early hx hi he he'
  have he₂ : 1-(resume f:ℝ) ≤ (outDeg f (i,j):ℝ) := by
    rw [←length]
    exact measureReal_mono (show Ioi (resume f) ⊆ {z | f (i,j,z)=true} from
      fun _ hz=>d.full_bit (d.X_lt.trans he) hj hz)
  change _ ≤ (inDeg f (x,i):ℝ)+outDeg f (i,j)
  unfold topLength at hi
  rw [d.edge_len] at hi
  linarith only [he₁,he₂,hi,show plateauCut (flipOuter f)=(resume f:ℝ) from rfl]

variable (h:Stable f r)
include h
lemma before : ∀ᵐ x:I,(x:ℝ)<plateauCut f → upperTrace f x≤resume f := by
  have hs := ae_fwd (ae_after (h.strict f d.meas (by
    filter_upwards [pair_bits d.meas] with _ hh h
    exact h.elim hh.1 hh.2) rfl))
  filter_upwards [inv_limits d.meas d.alt d.response,hs,volume.ae_ne (1:I)] with x he hh hn hx
  by_contra! h'
  obtain ⟨y,hy⟩:=lt_iSup_iff.mp h'
  obtain ⟨hy,hy'⟩:=lt_iSup_iff.mp hy
  obtain ⟨i,hi,hi',hv⟩:=choose_rank hy' hh
  obtain ⟨j,hj,hj',hu⟩:=choose_rank hy hv
  obtain ⟨hl,hr⟩:= no_full d.alt (lt_of_le_of_ne x.2.2 hn) hj' (d.qm.trans hi) (d.tm.trans hi)
  have ht : i < 1 := hi'.trans_le (show threshold f (x,y) ≤ 1 from (threshold f _).2.2)
  exact (d.high_price hx (he.1 hx) hi ht hj').not_gt ((hu hl hr).1.mp
    (bit_of_lt d.alt (hi'.trans_le (threshold_mono d.alt (show (x,y)≤(x,j) from ⟨le_rfl,hj.le⟩)))))

lemma left_closed : upperCut f=plateauCut f := by
  refine le_antisymm (upper_le_plateau f) (le_of_not_gt fun he=>?_ )
  obtain ⟨x,hx,hx',hh⟩ := regular_between (upperCut_box f).1 he (plateauCut_box f).2 (d.before h)
  exact d.m_lt.not_ge ((upper_after_cut d.alt hx).symm.trans_le (hh hx'))

#print axioms left_closed
end Segment
end Colouring.Continuum.WeightedLayer
