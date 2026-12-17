module

public import SharpChildOffer

@[expose] public section


/-! W13. At a fixed high second input, take the first input
arbitrarily close to one. The two bounding rows can be taken
on either side of the projected plateau start. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Offer
open ZPlateau Strip
variable {f:Rule} {r i y x z:I}

def Good (f:Rule) (r y:I) := ∀ᵐ i:I,
    lowerCut f< i → lowerCut (flipOuter f)< i →
    (1-(r:ℝ))*(1-t f) - (∫ x in Ioi (lowerCut (flipOuter f)),(outDeg f (y,x):ℝ)) ≤
    pairValue f r (i,y)

lemma single (hf:Measurable f) (ha:Alternating f) (hy:y<1)
    (hz:z<1) (hi:threshold f (z,i)=1) (hd : (r:ℝ)+plateauLength f≤1-(outDeg f (i,y):ℝ))
    (hj:t f-r<plateauLength f) (hx:(x:ℝ)≤plateauCut f) (hb:threshold f (x,y)< i)
    (hp:(1-(r:ℝ))*(1-t f) - (∫ x in Ioi (lowerCut (flipOuter f)),(outDeg f (y,x):ℝ)) ≤
      pairValue f r (i,y)) (h₀:plateauCut f≤(z:ℝ)) :
    (t f-r)*(1-t f-(outDeg f (i,y):ℝ)) ≤
      (1-(x:ℝ))*((z:ℝ)-r-(outDeg f (i,y):ℝ))+total (flipOuter f) := by
  have hn : (inDeg f (i,y):ℝ)≤1-(x:ℝ) := by
    have hu : {s | f (s,i,y)=true} ⊆ Ioi x :=
      fun _ hh => lt_of_not_ge fun h => hb.not_ge
        (threshold_of_bit ha (Bool.le_iff_imp.mp (ha h le_rfl le_rfl) hh))
    exact (measureReal_mono (μ:=volume) hu).trans_eq (ResetData.length _)
  have he := incoming hf ha hz hi y
  have hu := outgoing hf ha hy (show (outDeg f (i,y):ℝ) ≤ 1-t f by linarith only [hd,hj])
  have hw : 0 ≤ (z:ℝ)-r-(outDeg f (i,y):ℝ) := by
    unfold plateauLength at hd
    linarith only [hd,h₀]
  unfold pairValue at hp
  dsimp only at hp
  linarith only [hp,hu,he,mul_le_mul_of_nonneg_right hn hw]

lemma limit (hf:Measurable f) (ha:Alternating f) (hy:y<1)
    (hq:q f≤upperCut f) (hj:t f-r<plateauLength f)
    (hrq:r<lowerCut f) (hrt:r<lowerCut (flipOuter f))
    (hp:Good f r y)
    (hd : ∀ i:I,i<1 → (r:ℝ)+plateauLength f≤1-(outDeg f (i,y):ℝ))
    (hl : ∀ u:ℕ→I, (∀ n,u n<1) → Tendsto u atTop (𝓝 1) →
      Tendsto (fun n => (outDeg f (u n,y):ℝ)) atTop (𝓝 (1-inverseTrace (flipOuter f) y)))
    (hx : (x:ℝ)<plateauCut f) (hz : plateauCut f<(z:ℝ)) (hz':z<1) :
    (t f-r)*(inverseTrace (flipOuter f) y-t f) ≤
      (1-(x:ℝ))*((z:ℝ)-r-(1-inverseTrace (flipOuter f) y))+total (flipOuter f) := by
  obtain ⟨v,hv,he⟩ := plateau_after_cut ha hz
  obtain ⟨u,hu,ht,hs⟩ := Action.sample_high hp
  have hh := hl u hu ht
  have hb : lowerCut f < 1 := show q f<1 from
    (hq.trans (upper_le_plateau f)).trans_lt (hz.trans_le z.2.2)
  have hc : lowerCut (flipOuter f)<1 := by
    have hh : (r:ℝ)<q f := hrq
    unfold plateauLength at hj
    exact show t f<1 from by linarith only [hh,hq,hj,upper_le_plateau f]
  rw [show inverseTrace (flipOuter f) y-t f = 1-t f-(1-inverseTrace (flipOuter f) y) by ring]
  apply le_of_tendsto_of_tendsto ((hh.const_sub (1-t f)).const_mul (t f-r))
    (((hh.const_sub ((z:ℝ)-r)).const_mul (1-(x:ℝ))).add_const (total (flipOuter f)))
  filter_upwards [ht.eventually (lt_mem_nhds hb),ht.eventually (lt_mem_nhds hc),
    ht.eventually (lt_mem_nhds (plateau_before_cut ha hx y hy)),
    ht.eventually (lt_mem_nhds hv)] with n h₁ h₂ h₃ h₄
  have hi : threshold f (z,u n)=1 := le_antisymm (threshold f _).2.2
    (he.symm.trans_le (threshold_mono ha (show (z,v) ≤ (z,u n) from ⟨le_rfl,h₄.le⟩)))
  exact single hf ha hy hz' hi (hd _ (hu n)) hj hx.le h₃ (hs n h₁ h₂) hz.le

#print axioms limit
end Colouring.Continuum.WeightedLayer.Offer
