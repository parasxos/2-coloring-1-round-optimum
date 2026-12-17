module

public import TreeLiftStrict
public import TreeWeightedPairTrial

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian WeightedLayer PairStep
open Collapse (Bounded bbits bn byOut)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

/-! K08. Parent prices for a guarded replacement on the residual cube.
The hinge flags throughout refer to the original residual. -/

structure Adjusted (g h k:Rule) (l:I) (p:Pair) : Prop where
  prior : N (patch g h l k) (ι g l p.1) (ι g l p.2)=1-q g-Strip.L g l*(inDeg k p:ℝ)
  exact : (inDeg (residual g l) p:ℝ)≠1 →
    D (patch g h l k) (ι g l p.1) (ι g l p.2)=1-q g-Strip.L g l*(outDeg k p:ℝ)
  active : (inDeg (residual g l) p:ℝ)=1 → p.1<lowerCut (residual g l) ∧ lowerCut (residual g l)≤p.2

include a b c
theorem adjusted_prices (hk:Measurable k) : ∀ᵐ v:Pair, Adjusted g h k l v := by
  have hh:=measurable c.blocks.meas hk g l
  have hs:=prices_new a b c (law_one _ _) hk
  simp only [inc_one hh,out_one hh,inc_one hk,out_one hk,Pi.one_apply,integral_const,
    probReal_univ,one_smul,sub_self,mul_zero,add_zero] at hs
  filter_upwards [hs,rates a b c (regime a b c)] with v h₁ h₂
  exact ⟨h₁.1,h₁.2,h₂.active⟩

theorem adjusted_band (k:Rule) :
    let u:=patch g h l k
    ∀ᵐ p:Pair, lowerCut (residual g l)<p.2 →
    (inDeg (residual g l) p:ℝ)≠1 →
    ∀ᵐ z:I, z∈Strip.band g → z∉J g l ∧ u (ι g l p.1,ι g l p.2,z)≠true ∧
      1-incident u (ι g l p.1,ι g l p.2,z)=q g-N u (ι g l p.1) (ι g l p.2) := by
  intro u
  filter_upwards [paid_band a b c (regime a b c)] with v hv ht hn
  filter_upwards [hv ht hn] with z hz hz'
  obtain ⟨h₀,h₁,h₂⟩:=hz hz'
  have he : outDeg u (ι g l v.2,z)=outDeg h (ι g l v.2,z) := by
    have hu : ∀ y:I,u (ι g l v.2,z,y)=h (ι g l v.2,z,y) :=
      fun y=>ite_eq_right (show (ι g l v.2,z,y)∉cube g l from fun h=>h₀ h.2.1)
    unfold outDeg
    simp only [hu]
  refine ⟨h₀,?_,?_⟩
  · exact (show u (ι g l v.1,ι g l v.2,z)=h _ from
      ite_eq_right (show (ι g l v.1,ι g l v.2,z)∉cube g l from fun h=>h₀ h.2.2)).symm ▸ h₁
  change 1-(N h (ι g l v.1) (ι g l v.2)+(outDeg h (ι g l v.2,z):ℝ))=_ at h₂
  change 1-(N u (ι g l v.1) (ι g l v.2)+(outDeg u (ι g l v.2,z):ℝ))=_
  rw [he]
  linarith only [h₂]

#print axioms adjusted_band
end Colouring.Continuum.Residual.Arms.Swap.Lifting
