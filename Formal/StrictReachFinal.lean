module

public import StrictReachLength

@[expose] public section


/-! W13. The entire terminal interval attains the upper trace from every regular rank below the cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
open Hessian (N D W)
open Collapse (Bounded)
variable {f : Rule} {r i j x y : I} {ρ π d : ℝ}


theorem low_edge (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (_hp:Pinned f r) (_hp':Pinned (flipOuter f) r) (hr:0<r) (hq:r<lowerCut f)
    (_ht:r<lowerCut (flipOuter f))
    (hb:∀ᵐ x:I,x<lowerCut f → rise f x≤1+(r:ℝ)-q f-t f-ρ)
    (_hk:q f+t f<1+(r:ℝ)) (hl:0<t f-r-total (flipOuter f)/ρ) (hπ:0≤π) (hρ:0<ρ)
    (hm:plateauLength (flipOuter f)≤d) (hd:d<q f-r) (hd':d<t f-r+ρ)
    (he:(q f-r)*d<q f*(t f-r-total (flipOuter f)/ρ)+π) (hc:LowTest f r π) :
    ∀ᵐ p:I×I,p.1<lowerCut f → plateauCut (flipOuter f)<(p.2:ℝ) →
      threshold f p=upperTrace f p.1 := by
  have hv := ordered_reach hf ha hs hr hq hb hl hπ hρ hd he hc
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd hv),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd (spectator_lb ha hs)),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with p hu h₀ hn hx hy
  refine le_antisymm (threshold_le_upperTrace f p.1 (lt_of_le_of_ne p.2.2.2 hn)) (le_of_not_gt ?_)
  intro ht
  obtain ⟨y,h₁,h₂,hu,hl,hb,hn⟩ :=
    choose_rank ht (hu.and (h₀.and (hb.and (volume.ae_ne (lowerCut f)))))
  have hd₀ : d<D f p.1 y := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hp := hb h
      rw [rise] at hp
      have hh := hl h
      rw [tailWidth] at hh
      linarith only [hd',hp,hh]
    have hh : 0<D f p.1 y := lt_of_le_of_ne (inDeg (flipOuter f) (y,p.1)).2.1
      fun e => h₂.not_ge (le_of_outDeg_zero ha e.symm)
    exact hu hx h hh
  have hm' : 1-(p.2:ℝ)<D f p.1 y :=
    lt_trans (show 1-(p.2:ℝ)<plateauLength (flipOuter f) from sub_lt_sub_left hy _) (hm.trans_lt hd₀)
  exact h₁.not_ge (threshold_of_bit ha (Residual.Arms.last_bit ha hm'))

#print axioms low_edge


end Colouring.Continuum.WeightedLayer
