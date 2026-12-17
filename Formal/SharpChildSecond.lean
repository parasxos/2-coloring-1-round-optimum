module

public import SharpChildOfferStep

@[expose] public section


/-! W13. The upper endpoint estimate holds at almost every
column beyond the projection, before taking its right limit. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f:Rule} {r y:I}

private lemma remove_edges {p χ d t B:ℝ} (hp:0<p) (hu:p<1) (hc:0≤χ) (hv:χ≤1)
    (hd:0≤d) (ht:t-d<1-p)
    (he : ∀ x z:I,(x:ℝ)<p → p<(z:ℝ) → z<1 →
    (t-d)*(χ-t) ≤ (1-(x:ℝ))*((z:ℝ)-d-(1-χ))+B) :
    1-χ ≤ p-t+B/(1-p-(t-d)) := by
  rw [←sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr ht)]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hp (show p-ε/2<p by linarith only [hε]))
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hu (show p<p+ε/2 by linarith only [hε]))
  have h₀ := he ⟨x,(le_max_left ..).trans hx.le,(hx'.trans hu).le⟩
    ⟨z,(hp.trans hz).le,(lt_min_iff.mp hz').1.le⟩ hx' hz (lt_min_iff.mp hz').1
  change (t-d)*(χ-t)≤(1-x)*(z-d-(1-χ))+B at h₀
  have hh : (1-x)*(z-p) ≤ ε/2 := by
    linarith only [(lt_min_iff.mp hz').2,mul_nonneg (max_lt_iff.mp hx).1.le (sub_nonneg.mpr hz.le)]
  have he' : (p-x)*(p-d-(1-χ))≤ε/2 := by
    linarith only [(max_lt_iff.mp hx).2,mul_nonneg (sub_nonneg.mpr hx'.le)
      (show 0≤1-(p-d-(1-χ)) by linarith only [hu,hd,hv])]
  linarith only [hh,he',h₀]

theorem second_edge (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hl:q f≤upperCut f) (hm:t f≤upperCut (flipOuter f)) (hq:q f≤plateauCut (flipOuter f))
    (hj:t f-r<plateauLength f) (ht:HighTest f r)
    (hrq:r<lowerCut f) (hrt:r<lowerCut (flipOuter f)) :
    ∀ᵐ y:I,plateauCut (flipOuter f)<(y:ℝ) →
      1-inverseTrace (flipOuter f) y≤q f-t f+(plateauCut f-q f)+
        total (flipOuter f)/(plateauLength f-(t f-r)) := by
  have hm' := hm.trans (upper_le_plateau (flipOuter f))
  have hf' := flipOuter_meas hf
  have ha' := flipOuter_alt ha
  filter_upwards [volume.ae_ne (1:I),ae_rev (show ∀ᵐ p:I×I,_ from ht),
    in_high_limit hf' ha',inv_limits hf' ha' hs.flip,inverseD_ae ha'] with y hy hh hu he hd
  intro h
  have hp : Offer.Good f r y :=
    hh.mono fun _ hw h₁ h₂ => hw h₁ h₂ (hq.trans_lt h) (hm'.trans_lt h)
  have hc : ∀ i:I,i<1 → (r:ℝ)+plateauLength f≤1-(outDeg f (i,y):ℝ) := by
    intro i hi
    have hh : (outDeg f (i,y):ℝ) ≤ 1-inverseTrace (flipOuter f) y :=
      (upper_inverse hf' ha' y hi).trans_eq (congrArg (1-·) hd)
    have hw : (r:ℝ)+topLength f≤ inverseTrace (flipOuter f) y := he.2 h
    unfold plateauLength
    unfold topLength at hw
    linarith only [hw,hh,upper_le_plateau f]
  rw [show q f-t f+(plateauCut f-q f)=plateauCut f-t f by ring]
  have h₁ : 0<plateauCut f :=
    (r.2.1.trans_lt (show (r:ℝ)<q f from hrq)).trans_le (hl.trans (upper_le_plateau f))
  have h₂ : plateauCut f<1 := by
    unfold plateauLength at hj
    linarith only [hj,show (r:ℝ)<t f from hrt]
  exact remove_edges h₁ h₂ measureReal_nonneg measureReal_le_one r.2.1 hj
    (fun _ _ => Offer.limit hf ha (lt_of_le_of_ne y.2.2 hy) hl hj hrq hrt hp hc hu)

#print axioms second_edge
end Colouring.Continuum.WeightedLayer
