module

public import StrictWeightedSections
public import TreeSwapBottom
public import StrictWeightedPins
public import TreeWeightedBridge
public import SharpSupportParent

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

lemma charge (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Strip.L g l*(1-(r:ℝ))=1-2*q g := by
  rw [mul_sub,mul_one,hr,size_eq,add_sub_cancel_left,one_price]

include a b c d
set_option maxHeartbeats 600000 in
theorem response (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    OneAtTies (1-(r:ℝ)) (residual g l) := by
  have hq := (child_gap a c.blocks).1
  have hh : 0<Strip.L g l := sub_pos.mpr hq
  have ht := ι_ae₂ hq (inner_degrees a b c d)
  filter_upwards [ι_mem₃ hq,ι_ae₃ hq (strict_block a b c),ι_ae₃ hq c.blocks.residual,
    at_first (ι_ae₂ hq (hinge_in a b c d)),at_first (ι_ae₂ hq (in_region a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ι_ae₂ hq (in_region a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ι_ae₂ hq (cut_in a b c d)),
    at_first ht,measurePreserving_snd.quasiMeasurePreserving.ae ht,
    at_first (scaled_in a b c d),measurePreserving_snd.quasiMeasurePreserving.ae (scaled_out a b c d),
    measurePreserving_snd.quasiMeasurePreserving.ae (ι_ae₂ hq (A_mass a b c d))]
    with v hv hb hw hhg hr₁ hr₂ hu₀ hn hd hi ho hy
  obtain ⟨hx,hy',hz⟩ := hv
  have hv := hb hx (.inl hy') (.inl hz)
  have he : residual g l v=true ↔ h (ι₃ g l v)≠true := by
    rw [hw hx.2 hy'.2 hz.2]
    cases he:g (ι₃ g l v) <;> simp [residual,he]
  have hi' : incident (residual g l) v=(inDeg (residual g l) (v.1,v.2.1):ℝ)+outDeg (residual g l) v.2 := rfl
  rw [he,hi',← mul_le_mul_iff_right₀ hh,mul_add,hi.1,ho.1,charge hr]
  have hk := (hn hx hy').1
  have hj := (hd hy' hz).2
  change N h (ι g l v.1) (ι g l v.2.1)=_ at hk
  change D h (ι g l v.2.1) (ι g l v.2.2)=_ at hj
  change _ ↔ N h (ι g l v.1) (ι g l v.2.1)+D h (ι g l v.2.1) (ι g l v.2.2)<1 at hv
  rw [hk,hj] at hv
  constructor
  · intro hn
    by_cases hz₀ : incomingTrace g l (ι₂ g l v.2) = 0
    · have h₀ := hy hy' hz
      rw [hz₀,mul_zero] at h₀
      linarith only [h₀,not_lt.mp (mt hv.mpr hn)]
    have hl := (hu₀ hy' hz).2.resolve_left hz₀
    have hu : inDeg g (ι₂ g l v.2)≤l :=
      by_contra fun h => hz₀ (indicator_of_notMem (show ι₂ g l v.2∉{v |inDeg g v≤l} from h) _)
    have h₀ := (hr₂ hy' hz hu).1
    rcases hhg hx hy' with ⟨_,h'⟩|⟨h',_⟩
    · exact ((hr₁ hx hy' h').2 h₀).elim
    change q g ≤ N h (ι g l v.1) (ι g l v.2.1) at h'
    linarith only [h',hl,hk]
  intro h₀ hf
  have hu : ¬inDeg g (ι₂ g l v.2)≤l := by
    intro ht
    apply cut_high (flipOuter_alt a.flat.alt) (x:=ι g l v.2.2) (y:=ι g l v.2.1) ht hx.2
    exact (hw hx.2 hy'.2 hz.2).symm.trans hf
  have hm := hy hy' hz
  rw [incomingTrace,indicator_of_notMem (show ι₂ g l v.2∉{v |inDeg g v≤l} from hu),mul_zero] at hm
  linarith only [hv.mp hf,hm,h₀]

#print axioms response
end Colouring.Continuum.Residual.Arms.Swap
