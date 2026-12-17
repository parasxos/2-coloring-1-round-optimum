module

public import TreeWeightedSelected
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}

def Stem (f:Rule) (r:I) := ∀ x:I,lowerCut f<x → ∃ y:I,r<y ∧ upperTrace f y<x
abbrev topLength (f:Rule) := 1-upperCut f
abbrev plateauLength (f:Rule) := 1-plateauCut f
abbrev plateauRank (f:Rule) : I := ⟨plateauCut f,plateauCut_box f⟩

theorem top_sign (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    ∀ᵐ v:Pair,threshold f v=1 ↔ 1+(r:ℝ) ≤ inverseTrace f v.1+inverseTrace (flipOuter f) v.2 := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.2,p.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have hp := mp.quasiMeasurePreserving.ae (show ∀ᵐ p:T,_ from hs)
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [OneAtTies.central_sign hf ha hs,Measure.ae_ae_of_ae_prod hp,
    measurePreserving_fst.quasiMeasurePreserving.ae (inverseD_ae ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (inverseD_ae (flipOuter_alt ha))]
    with v he hh hx hy
  rw [sub_sub_cancel] at he
  refine ⟨he.1,fun h => ?_⟩
  have hu : {z|f (v.1,z,v.2)=true}=ᵐ[volume] univ := by
    filter_upwards [hh,volume.ae_ne (1:I)] with z hz hn
    have h₀ : z < 1 := lt_of_le_of_ne z.2.2 hn
    have hi := (upper_inverse hf ha v.1 h₀).trans_eq (congrArg (1-·) hx)
    have ho : (outDeg f (z,v.2):ℝ)≤1-inverseTrace (flipOuter f) v.2 :=
      (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) v.2 h₀).trans_eq (congrArg (1-·) hy)
    refine iff_of_true (hz.mpr ?_) (mem_univ _)
    change (inDeg f (v.1,z):ℝ)+outDeg f (z,v.2)≤_
    linarith only [hi,ho,h]
  apply Subtype.ext
  change volume.real {z|f (v.1,z,v.2)=true}=1
  rw [measureReal_congr hu,probReal_univ]

theorem inv_limits (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    ∀ᵐ x:I,
      ((x:ℝ)<plateauCut f → inverseTrace f x≤(r:ℝ)+topLength (flipOuter f)) ∧
      (plateauCut f<(x:ℝ) → (r:ℝ)+topLength (flipOuter f) ≤ inverseTrace f x) := by
  filter_upwards [ae_fwd (top_sign hf ha hs)] with x hx
  unfold topLength
  constructor
  · intro hm
    have hn := plateau_before_cut ha hm
    by_contra! h'
    have hb : 1+(r:ℝ)-inverseTrace f x < upperCut (flipOuter f) := by linarith only [h']
    have hw₀ : inverseTrace f x ≤ 1 := measureReal_le_one
    obtain ⟨z,hz,hz',_⟩ := regular_between (by linarith only [r.2.1,hw₀]) hb (upperCut_box _).2
      (Eventually.of_forall (fun _ => trivial))
    have hu := upper_before_cut (flipOuter_alt ha) hz'
    obtain ⟨y,hy,he⟩ := high_hit hu hx
    have hw : (z:ℝ) ≤ inverseTrace (flipOuter f) y :=
      le_inverseTrace (flipOuter_alt ha) hy.1.le
    exact (hn y hy.2).ne (he.mpr (by linarith only [hz,hw]))
  intro hm
  obtain ⟨z,hz,he⟩ := plateau_after_cut ha hm
  obtain ⟨y,hy,hv⟩ := high_hit hz hx
  have hw : threshold f (x,y) = 1 := le_antisymm (threshold f (x,y)).2.2
    (he.symm.trans_le (threshold_mono ha (show (x,z) ≤ (x,y) from ⟨le_rfl,hy.1.le⟩)))
  have hh := hv.mp hw
  change 1+(r:ℝ) ≤ inverseTrace f x+inverseTrace (flipOuter f) y at hh
  linarith only [hh,le_upper_cut (f:=flipOuter f) hy.2]

theorem top_projection (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    {x:I} (hx:(r:ℝ)+topLength (flipOuter f)<(x:ℝ)) :
    plateauCut f≤(upperTrace f x:ℝ) := by
  by_contra! hh
  obtain ⟨y,hy,hy',hi⟩ := regular_between (upperTrace f x).2.1 hh (plateauCut_box _).2
    (inv_limits hf ha hs)
  exact hx.not_ge ((le_inverseTrace ha (z:=x) (x:=y) hy.le).trans (hi.1 hy'))

#print axioms top_sign
#print axioms inv_limits
#print axioms top_projection
end Colouring.Continuum.WeightedLayer
