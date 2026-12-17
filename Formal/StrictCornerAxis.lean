module

public import StrictCornerPrice

@[expose] public section


/-! W09. A uniform positive outgoing section and a forbidden incoming price force continuity at the initial cut. -/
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

open WeightedLayer
lemma stem_le (ha:Alternating f) (hp:Pinned f r) (hx:x<r) : upperTrace f x≤lowerCut f := by
  by_contra! h
  obtain ⟨z,hz⟩ := lt_iSup_iff.mp h
  obtain ⟨hz',hz''⟩ := lt_iSup_iff.mp hz
  obtain ⟨i,hi,hi',he⟩ := choose_rank hz'' (ae_fwd (ae_before hp))
  obtain ⟨w,hw,hw',ht⟩ := choose_rank hz' he
  obtain ⟨y,hy,hy',hk⟩ := choose_rank hx ht
  exact hi.not_ge ((le_lowerTrace_of_inDeg_one ha (hk hy'
    (Bool.le_iff_imp.mp (ha hy.le le_rfl hw.le) (bit_of_lt ha hi')))).trans (lower_le_cut hw'))

lemma last_bit (ha:Alternating f) (hd:1-(y:ℝ)<(outDeg f (x,i):ℝ)) :
    f (x,i,y)=true := by
  by_contra h
  rw [←ResetData.length] at hd
  refine hd.not_ge (measureReal_mono ?_)
  intro z hz
  exact lt_of_not_ge fun h' => h (Bool.le_iff_imp.mp (ha le_rfl le_rfl h') hz)

lemma stem_right (ha:Alternating f) (hp:Pinned f r)
    (ht:∀ᵐ v:Pair,(inDeg f v:ℝ)≠1-(r:ℝ))
    {u:I} (hu:r<u) {δ:ℝ} (hd:0<δ)
    (hj:∀ᵐ v:Pair,v.1<u → 0<(outDeg f v:ℝ) → δ≤(outDeg f v:ℝ)) :
    ∀ x:I,lowerCut f<x → ∃ y:I,r<y ∧ upperTrace f y<x := by
  intro x hx
  by_contra! he
  obtain ⟨b,hb,hb',hc,hw⟩ := choose_rank hx ((ae_rev hj).and (ae_fwd ht))
  obtain ⟨z,hz,hz',hn⟩ := regular_between (show 0 ≤ max (1-δ) 0 from le_max_right _ _)
    (show max (1-δ) 0<1 by exact max_lt (by linarith) zero_lt_one) le_rfl hw
  apply hn
  change volume.real {y | f (y,b,z)=true}=_
  rw [← ResetData.length]
  apply measureReal_congr
  filter_upwards [volume.ae_ne r] with y hy
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => hb.not_ge
      (((threshold_of_bit ha h).trans (threshold_le_upperTrace f y hz')).trans
        (stem_le ha hp h'))) hy.symm
  obtain ⟨w,h₀,h₁,h₂⟩ := choose_rank (lt_min hu (show r<y from h)) hc
  have hh : 0<(outDeg f (w,b):ℝ) :=
    lt_of_le_of_ne (outDeg f (w,b)).2.1 fun e =>
      hb'.not_ge ((he w h₀).trans (le_of_outDeg_zero ha e.symm))
  have hz₀ : 1-δ<(z:ℝ) := (le_max_left _ _).trans_lt hz
  have hz₁ : 1-(z:ℝ)<(outDeg f (w,b):ℝ) :=
    (show 1-(z:ℝ)<δ by linarith only [hz₀]).trans_le (h₂ (lt_min_iff.mp h₁).1 hh)
  exact Bool.le_iff_imp.mp (ha (lt_min_iff.mp h₁).2.le le_rfl le_rfl) (last_bit ha hz₁)

#print axioms stem_le
#print axioms stem_right


end Colouring.Continuum.Residual.Arms
