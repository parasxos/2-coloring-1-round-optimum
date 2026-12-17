module

public import TreeWeightedPairData
public import StrictCornerPrice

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

open PairStep
variable {U V S : Set I}

def back (g:Rule) (l x:I) := σ (Tree.norm (lowerCut g) (σ l) x)

lemma back_meas (g:Rule) (l:I) : Measurable (back g l) :=
  unitInterval.measurable_symm.comp (Tree.norm_meas _ _)

lemma back_ι (hq:lowerCut g<σ l) {x:I} (hx:ι g l x∈J g l) :
    back g l (ι g l x)=x := by
  apply Subtype.ext
  rw [back,unitInterval.coe_symm_eq,Tree.norm_val hq ⟨hx.1,hx.2.le⟩,ι_val hq]
  change 1-(((σ l:ℝ)-Strip.L g l*(x:ℝ)-q g)/Strip.L g l)=(x:ℝ)
  rw [sub_eq_iff_eq_add',eq_comm,←eq_sub_iff_add_eq,div_eq_iff (show Strip.L g l≠0 from
    (show 0<Strip.L g l from sub_pos.mpr hq).ne'),Strip.L]
  ring

def side (g:Rule) (l:I) (U:I→Prop) (S:Set I) (z:I) (b:Bool) : Bool :=
  if z∈J g l then decide (¬U (back g l z)) else if z∈S then true else b

lemma side_meas (g:Rule) (l:I) (hU:MeasurableSet U) (hS:MeasurableSet S)
    {z:T→I} (hz:Measurable z) (hh:Measurable h) :
    Measurable (fun v:T => side g l (·∈U) S (z v) (h v)) := by
  have he : Measurable (fun x:I => decide (x∉U)) := by
    exact measurable_to_bool (by rw [show (fun x:I=>decide (x∉U)) ⁻¹' {true}=Uᶜ by ext x; simp];exact hU.compl)
  exact Measurable.ite (measurableSet_Ioo.preimage hz) (he.comp ((back_meas g l).comp hz))
    (Measurable.ite (hS.preimage hz) measurable_const hh)

lemma bit_as (h:Rule) (v:T) : bit (h v)=bits h v := by
  cases he:h v <;> simp [bit,bits,event,indicator,he]

lemma line_change (hq:lowerCut g<σ l) (hU:MeasurableSet U) (hS:MeasurableSet S)
    {H:I→Bool} {F X:I→ℝ} {v:ℝ} (hh:Measurable H) (hF:Bounded F) (_hX:Bounded X)
    (he : ∀ᵐ x:I,1-bit (H (ι g l x))=X x)
    (hw : ∀ᵐ z:I,z∈S → z∉J g l ∧ H z≠true ∧ F z=v) :
    (∫ z, F z*(bit (side g l (·∈U) S z (H z))-bit (H z))) =
      Strip.L g l*(∫ x, F (ι g l x)*(X x-U.indicator (1:I→ℝ) x))+volume.real S*v := by
  let G := fun z => F z*(bit (side g l (·∈U) S z (H z))-bit (H z))
  have hs : Measurable (fun z => side g l (·∈U) S z (H z)) :=
    Measurable.ite measurableSet_Ioo (show Measurable ((fun x:I=>decide (x∉U)) ∘ back g l) from
      (show Measurable (fun x:I => decide (x∉U)) from measurable_to_bool
        (by rw [show (fun x:I=>decide (x∉U)) ⁻¹' {true}=Uᶜ by ext x; simp];exact hU.compl)).comp (back_meas _ _)) (Measurable.ite hS measurable_const hh)
  have bd {G:I→Bool} (hm:Measurable G) : Bounded (fun z=>bit (G z)) :=
    Bounded.unit ((measurable_of_finite bit).comp hm) (by intro z;cases hz:G z <;>simp [bit])
  have hb : Bounded G := hF.mul ((bd hs).sub (bd hh))
  have eq : G=ᵐ[volume] fun z => (J g l).indicator G z + S.indicator (fun _=>v) z := by
    filter_upwards [hw] with z hz
    by_cases h : z∈S
    · obtain ⟨hj,ht,hv⟩ := hz h
      simp only [indicator,h,hj,G,side,bit,ht,hv];simp
    by_cases hj:z∈J g l <;>simp only [indicator,h,hj,G,side] <;>simp
  change (∫ z,G z)=_
  rw [integral_congr_ae eq,integral_add (hb.int.indicator measurableSet_Ioo)
    ((integrable_const v).indicator hS),integral_indicator hS,setIntegral_const,smul_eq_mul,
    integral_indicator measurableSet_Ioo,ι_integral hq hb]
  congr 2
  apply integral_congr_ae
  filter_upwards [ι_mem hq,he] with x hx hw
  change _*_=_
  by_cases hu:x∈U <;>simp [side,hx,back_ι hq hx,indicator,hu,bit,←hw] <;>ring

#print axioms line_change
end Colouring.Continuum.Residual.Arms.Swap
