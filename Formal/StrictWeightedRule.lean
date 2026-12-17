module

public import StrictWeightedProducts
public import StrictWeightedRaw

@[expose] public section


/-! W07. Normalized reflected complement and exact incoming and outgoing degrees. -/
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

def residual (g:Rule) (l:I) : Rule := fun v => !(g (ι₃ g l v))
variable (hq:lowerCut g<σ l)
include hq
lemma ι_mem₂ : ∀ᵐ v:Pair,(ι₂ g l v).1∈J g l ∧ (ι₂ g l v).2∈J g l :=
  (measurePreserving_fst.quasiMeasurePreserving.ae (ι_mem hq)).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (ι_mem hq))
lemma ι_mem₃ : ∀ᵐ v:T,(ι₃ g l v).1∈J g l ∧ (ι₃ g l v).2.1∈J g l ∧ (ι₃ g l v).2.2∈J g l :=
  (measurePreserving_fst.quasiMeasurePreserving.ae (ι_mem hq)).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (ι_mem₂ hq))
lemma residual_meas (hf:Measurable g) : Measurable (residual g l) :=
  (measurable_of_finite Bool.not).comp (hf.comp (ι_pres₃ hq).measurable)
lemma residual_alt (ha:Alternating g) : Alternating (residual g l) := by
  intro a b c x y z hx hy hz
  have e : g (ι₃ g l (x,y,z)) ≤ g (ι₃ g l (a,b,c)) :=
    ha (ι_antitone hq hx) (ι_antitone hq hy) (ι_antitone hq hz)
  exact (show ∀ x y : Bool, x ≤ y → (!y) ≤ (!x) by decide) _ _ e

omit hq in
lemma residual_bit (g:Rule) (l:I) (v:T) :
    bits (residual g l) v=1-bits g (ι₃ g l v) := by
  cases hg:g (ι₃ g l v) <;> simp [bits,event,indicator,residual,hg]
variable (hf:Measurable g)
include hf
lemma residual_prior (v:Pair) :
    Strip.L g l*(inDeg (residual g l) v:ℝ)=inMiss g l (ι g l v.1) (ι g l v.2) := by
  have he : Bounded (fun z => 1-bits g (z,ι₂ g l v)) :=
    (paid_bd hf).comp (measurable_id.prodMk measurable_const)
  change Strip.L g l*Collapse.n (residual g l) v=_
  erw [←Collapse.int_in (residual_meas hq hf),inMiss,ι_integral hq he]
  exact congrArg (Strip.L g l * ·) (integral_congr_ae (Eventually.of_forall fun z =>
    residual_bit g l (z,v)))

lemma residual_after (v:Pair) :
    Strip.L g l*(outDeg (residual g l) v:ℝ)=outMiss g l (ι g l v.1) (ι g l v.2) := by
  have he : Bounded (fun z => 1-bits g (ι g l v.1,ι g l v.2,z)) :=
    (paid_bd hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change Strip.L g l*Collapse.Y (residual g l) v=_
  erw [←Collapse.int_out (residual_meas hq hf),outMiss,ι_integral hq he]
  exact congrArg (Strip.L g l * ·) (integral_congr_ae (Eventually.of_forall fun z =>
    residual_bit g l (v.1,v.2,z)))

#print axioms residual_after
#print axioms residual_prior


end Colouring.Continuum.Residual.Arms
