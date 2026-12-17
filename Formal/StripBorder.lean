module

public import StripJoin
public import StrictShellSingle
public import TreeSplitSections

@[expose] public section


/-! A07. On the innermost complete block the two marker sections
are exact thresholds. The two exterior prices survive the reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

variable {r : I}

theorem border (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (bl : Split.Block g h r (σ l))
    (hr : ∀ᵐ x, σ l < x → x < r → p.lo x = σ l ∧ p.hi x = r) :
    ∀ᵐ i, σ (firstLow f) < i → i<σ l →
      ((mark h b.meas i).single g l).Border g h r (σ l) := by
  have hd := unitInterval.symm_le_symm.mpr b.flat
  have hN := ae_rev (bl.inc_charge c hd Bounded.one)
  filter_upwards [ae_rev (ae_before b.cube),ae_rev (ae_before (b.lower_pin c)),
    ae_rev (ae_after b.wing),ae_rev (ae_after (b.upper_pin c)),ae_rev (ae_after (b.low_out c)),
    single_low c b] with i hc hp hw hu ho hL hi hil
  have hq := ShellLimit.upper c hi
  refine ⟨?_,?_,?_,hL hi hil⟩
  · filter_upwards [hc,hp,hr] with x hx hx' hxl hI
    obtain ⟨hl,hh⟩ := hxl hI.1 hI.2
    filter_upwards [hx,hx',volume.ae_ne (lowerCut g),volume.ae_ne r] with z hz hz' hn hn'
    change Marker.setTo (J g l ×ˢ J g l) 1 (mark h b.meas i).right (z,x) = _
    rw [Marker.keep (show (z,x) ∉ J g l ×ˢ J g l from fun H => hI.1.not_gt H.2.2)]
    change W h z x i = _
    have hxq := (hq.trans hil).trans hI.1
    rcases lt_or_gt_of_ne hn with h₁|h₁
    · exact (W_false (hz' h₁ (hi.trans (hil.trans hI.1)))).trans
        (indicator_of_notMem (show z ∉ Ioi r from (h₁.trans (hxq.trans hI.2)).not_gt) _).symm
    have hc' := hz h₁ hxq hq (.inr (.inl hI.1))
    rw [hl,hh] at hc'
    rcases lt_or_gt_of_ne hn' with h₂|h₂
    · rw [W_false (hc'.mpr ⟨hI.1,h₂,hil⟩),Marker.tailBit,
        indicator_of_notMem (show z ∉ Ioi r from h₂.not_gt)]
    have hb : h (z,x,i) = true := by
      by_contra hb
      exact h₂.not_gt (hc'.mp hb).2.1
    rw [W_true hb,Marker.tailBit,indicator_of_mem (show z ∈ Ioi r from h₂)]
    rfl
  · filter_upwards [hw,hu,ho,hr] with x hx hx' hx'' he hI
    filter_upwards [hx,hx',hx'',volume.ae_ne (lowerCut g),volume.ae_ne (lowerCut (flipOuter g))]
      with z hw' hu' ho' hn hn'
    change Marker.setTo (J g l ×ˢ zone g l) 0 (mark h b.meas i).center (x,z) = _
    rw [Marker.keep (show (x,z) ∉ J g l ×ˢ zone g l from fun H => hI.1.not_gt H.1.2)]
    change W h x i z = _
    rcases lt_or_gt_of_ne hn' with h₁|h₁
    · rw [W_false (ho' (lt_trans (Layer.less_cut c) (show q g < (i:ℝ) from hq)) h₁),Marker.tailBit,
        indicator_of_notMem (show z ∉ Ioi (lowerCut (flipOuter g)) from h₁.not_gt)]
    rw [Marker.tailBit,indicator_of_mem (show z ∈ Ioi (lowerCut (flipOuter g)) from h₁)]
    apply W_true
    rcases lt_or_gt_of_ne hn with h₂|h₂
    · exact (hw' ((hq.trans hil).trans hI.1) hq h₁ h₂ (.inl hI.1)).mpr
        ⟨hI.1,by rw [(he hI.1 hI.2).1]; exact hil⟩
    exact hu' hI.1 hq hil h₂
  · filter_upwards [hN] with x hx hI
    filter_upwards [hx] with z hz hz'
    have he := hz hz' hI
    rw [Split.upper_one,Split.inc] at he
    simp only [Pi.one_apply,one_mul] at he
    exact (N_integral b.meas z x).symm.trans he

#print axioms border
end Colouring.Continuum.Strip
