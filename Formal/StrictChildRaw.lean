module

public import StrictChildMissing
public import Positive
public import TreeBinary

@[expose] public section


/-! E05. Scale the signed shell deficit back to actual volume,
and integrate it against the full unrestricted child score loss.
The child's coordinates run from the outermost ranks inwards. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child
open Colouring.Tree

variable {f : Rule} {t b : I} {τ : ℝ}

def law (t : I) := ProbabilityTheory.cond volume (Ioi t)

lemma prob (ht : t < 1) : IsProbabilityMeasure (law t) :=
  ProbabilityTheory.cond_isProbabilityMeasure (by
    rw [unitInterval.volume_Ioi]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne')

def slice (hf : Measurable f) (ha : Alternating f) (t : I) : Sharp.Child.Shell I where
  A := fun x y => bits f (t,max t x,max t y)
  B := fun x y => bits f (max t x,t,max t y)
  C := fun x y => bits f (max t y,max t x,t)
  U := fun x => bits f (max t x,t,t)
  V := fun x => bits f (t,t,max t x)
  hA := (bits_meas hf).comp (by fun_prop)
  hB := (bits_meas hf).comp (by fun_prop)
  hC := (bits_meas hf).comp (by fun_prop)
  hU := (bits_meas hf).comp (by fun_prop)
  hV := (bits_meas hf).comp (by fun_prop)
  A' := fun _ _ => bits_bounds _ _
  B' := fun _ _ => bits_bounds _ _
  C' := fun _ _ => bits_bounds _ _
  U' := fun _ => bits_bounds _ _
  V' := fun _ => bits_bounds _ _
  AV := fun _ _ => bits_alt ha le_rfl (le_max_left _ _) le_rfl
  CU := fun _ _ => bits_alt ha le_rfl (le_max_left _ _) le_rfl
  UB := fun _ _ => bits_alt ha le_rfl le_rfl (le_max_left _ _)
  VB := fun _ _ => bits_alt ha (le_max_left _ _) le_rfl le_rfl

def raw (f : Rule) (τ : ℝ) (t : I) :=
  Sharp.overlapShell (bits f) t - τ*(Sharp.meanShell (bits f) t - (1-(t:ℝ))^2)

def loss (f : Rule) (τ : ℝ) := 8*gamma*τ^4 - gainAt τ (event f)

lemma scale_eq (hf : Measurable f) (ha : Alternating f) (ht : t < 1) (hp : 0 < τ) :
    raw f τ t = τ*(1-(t:ℝ))^2 * (slice hf ha t).deficit (law t) ((1-(t:ℝ))/τ) := by
  have hs : 0 < 1-(t:ℝ) := sub_pos.mpr ht
  have h₁ := Sharp.unscale3 t (fun x y z => bits f (t,x,y)*bits f (z,t,x))
  have h₂ := Sharp.unscale3 t (fun x y z => bits f (y,x,t)*bits f (x,t,z))
  simp only [integral_const_mul,integral_mul_const] at h₁ h₂
  open Sharp.Child.Shell in
    simp only [deficit,missing,Sharp.Child.Shell.left,right,col,row,slice,law]
  rw [h₁,h₂,Sharp.unscale2 t (fun x y => bits f (t,x,y)),
    Sharp.unscale2 t (fun x y => bits f (y,x,t)),Sharp.unscale2 t (fun x y => bits f (x,t,y))]
  unfold raw Sharp.overlapShell Sharp.meanShell
  field_simp
  ring

lemma raw_nonneg (hf : Measurable f) (ha : Alternating f) (ht : t < 1)
    (hp : 0 < τ) (hz : 9/8*τ ≤ 1-(t:ℝ)) : 0 ≤ raw f τ t := by
  have := prob ht
  rw [scale_eq hf ha ht hp]
  exact mul_nonneg (mul_nonneg hp.le (sq_nonneg _))
    (Sharp.Child.Shell.ordinary _ _ ((le_div_iff₀ hp).mpr hz))

lemma loss_nonneg (hf : Measurable f) (hp : 0 < τ) : 0 ≤ loss f τ :=
  sub_nonneg.mpr (universal_support (event_meas hf) τ hp)

lemma pair_bits (f : Rule) : Sharp.pair (bits f) = (both (event f)).indicator 1 := by
  funext p
  simp only [Sharp.pair,bits,indicator,both,left,mem_inter_iff,mem_preimage,Pi.one_apply]
  split_ifs <;> simp_all [Tree.left]

lemma raw_sum (hf : Measurable f) (hp : 0 < τ) (hb : b < 1) :
    IntegrableOn (raw f τ) (Iic b) volume ∧ (∫ t in Iic b, raw f τ t) ≤ loss f τ := by
  obtain ⟨hm,im⟩ := Sharp.mean_split b (bits_meas hf) (bits_bounds f)
  obtain ⟨hj,ij⟩ := Sharp.collision_split b (bits_meas hf) (bits_bounds f)
  have ix : IntegrableOn (fun t : I => (1-(t:ℝ))^2) (Iic b) volume :=
    (show Continuous (fun t : I => (1-(t:ℝ))^2) by fun_prop).continuousOn.integrableOn_compact
      isClosed_Iic.isCompact
  refine ⟨ij.sub ((im.sub ix).const_mul τ),?_⟩
  have hm₃ : MeasurableSet (Sharp.highTriple b) :=
    measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  have hm₄ : MeasurableSet (Sharp.highQuad b) := measurableSet_Ioi.prod hm₃
  have he : both (event f) ∩ Sharp.highQuad b = both (event f ∩ Sharp.highTriple b) := by
    ext x; simp only [both,Sharp.highQuad,Sharp.highTriple,left,mem_inter_iff,mem_preimage,mem_prod]
    tauto
  rw [pair_bits,mass_outside (both_meas (event_meas hf)) hm₄,he] at hj
  have hu : (∫ p in (Sharp.highTriple b)ᶜ, bits f p) =
      M (event f)-M (event f ∩ Sharp.highTriple b) := mass_outside (event_meas hf) hm₃
  rw [hu] at hm
  let g := event f ∩ Sharp.highTriple b
  have hg := (event_meas hf).inter hm₃
  have sub : g ⊆ Ioc b 1 ×ˢ Ioc b 1 ×ˢ Ioc b 1 :=
    fun p h => ⟨⟨h.2.1,p.1.2.2⟩,⟨h.2.2.1,p.2.1.2.2⟩,⟨h.2.2.2,p.2.2.2.2⟩⟩
  obtain ⟨r,hr,h₁,h₂⟩ := unscale hb hg sub
  have hs : 0 < 1-(b:ℝ) := sub_pos.mpr hb
  obtain ⟨v,hv,hv',e₁,e₂⟩ := extension (show (0:I) < σ b from hs) le_rfl hr
  rw [sub_self,zero_div,add_zero,show (σ b:ℝ) = 1-(b:ℝ) from rfl,← h₁] at e₁
  rw [show (σ b:ℝ) = 1-(b:ℝ) from rfl,← h₂] at e₂
  have h := support_on_cube hp hv hv'
  rw [e₁,e₂,show (σ b:ℝ) = 1-(b:ℝ) from rfl] at h
  change _ ≤ J (event f)-J (event f ∩ Sharp.highTriple b) at hj
  unfold raw loss gainAt
  erw [integral_sub ij ((im.sub ix).const_mul τ),integral_const_mul,integral_sub im ix,
    Sharp.reference_mass]
  linarith only [h,hj,mul_le_mul_of_nonneg_left hm hp.le]

#print axioms scale_eq
#print axioms raw_sum
end Colouring.Continuum.Child
