module

public import TreeGiftArea

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)


variable {f:Rule} {r x y : I}


variable (d:Swap.Ready f r) (s:State f r)
include s
lemma zero_cost : ∀ᵐ y:I,y<lowerCut f → (∫ z in Ioi (upperTrace f y),D f y z)=0 := by
  filter_upwards [ae_fwd s.none_left,ae_fwd s.nondegenerate] with y hy hn hl
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hy,hn] with z hz ht he
  exact hz (ht.mpr ⟨hl,he⟩)

open PairStep

include d
theorem diagonal (o:Stable f r) (hgap:Swap.ShortGap f r) :
    ∀ᵐ p:Pair,p.1∈short f r → p.2∈short f r →
      (1-(r:ℝ))^2 -
      (t f-r+WeightedLayer.rise (flipOuter f) p.1)*(q f-r+WeightedLayer.rise f p.2) +
      gift f r p.1 ≤ WeightedLayer.pairValue f r p := by
  have ha:=s.alt
  have hf:=s.meas
  have hu:=U_meas ha r
  have hv:=V_meas ha r
  obtain ⟨gu,gv⟩:=protected_offer d s
  have he:=ordered_response_of_gain hf _ _ hu hv (guard_gain hf o
    (PairStep.trial_meas inward hu) (PairStep.trial_meas outward hv) gu gv)
  filter_upwards [he,measurePreserving_fst.quasiMeasurePreserving.ae hgap,
    measurePreserving_fst.quasiMeasurePreserving.ae (zero_cost s.flip),
    measurePreserving_snd.quasiMeasurePreserving.ae (zero_cost s),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hg hx hy hn hl hr
  have hy':0<p.2:=lt_of_le_of_ne p.2.2.1 hn.symm
  have hd:Disjoint (Ioi (upperTrace f p.2)) (extras f r p.1) :=
    disjoint_left.mpr fun _ h h' => h'.1.not_ge ((lowerCut_le_upperTrace f hy').trans (le_of_lt h))
  have hm:=extras_meas ha r p.1
  have hi : Integrable (fun z=>D f p.2 z) volume :=
    ((D_bd hf).comp (show Measurable (fun z:I=>(p.2,z)) by fun_prop)).int
  change (1-(r:ℝ))*(volume.real (giveU f r p)+volume.real (giveV f r p))-
    volume.real (giveU f r p)*volume.real (giveV f r p)-
    (∫ z in giveU f r p,D (flipOuter f) p.1 z)-
    (∫ z in giveV f r p,D f p.2 z) ≤ WeightedLayer.pairValue f r p at hp
  rw [giveU,giveV,if_pos hr,if_pos hl,measureReal_union hd hm,mass_upper,mass_upper,
    hx hl.1,setIntegral_union hd hm hi.integrableOn hi.integrableOn,hy (short_left d hr)] at hp
  rw [← extra_value d (hg hl.1) hr hy']
  unfold WeightedLayer.rise t
  linarith only [hp]

#print axioms diagonal

end Colouring.Continuum.Residual.Arms.Lift

