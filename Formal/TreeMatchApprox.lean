module

public import StrictMatchOffer
public import SharpMatchBare

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Layer
open ResetData PairStep
open Hessian (N D)
open Strip.Layer (extendRule)
variable {Y Z J:Set I} {m u : I}

/-! K07. Transfer weighted ordered offers to a nearly empty incoming
column. The new price must also be charged to every outgoing change. -/

lemma transfer (hh:Measurable h)
    (hin:∀ᵐ x:I,(m<x → h (x,i,j)=true) ∧ (h (x,i,j)=true → m<x ∨ x∈J))
    (he : ∀ᵐ x, x ∈ J → N h x i = N h x y) :
    offer h r i j (Ioi m) (Ioi u) - bid h r i j =
      offer h r y j (Ioi m) (Ioi u) - offer h r y j (inc h i j) (outSet h i j) := by
  unfold bid offer
  rw [pay_orig hh]
  linarith only [price_transfer (t:=u) hh hin he]

lemma approximate_weighted (hh:Measurable h)
    (hin:∀ᵐ x:I,(m<x → h (x,i,j)=true) ∧ (h (x,i,j)=true → m<x ∨ x∈J))
    (hout:∀ᵐ z:I,h (i,j,z)=true → u<z)
    (hd:∀ᵐ z,u<z → D h j z≤(m:ℝ)-r) :
    1-(m:ℝ)-N h i j ≤ offer h r i j (Ioi m) (Ioi u) - bid h r i j := by
  have hs : Ioi m ≤ᵐ[volume] inc h i j := hin.mono fun _ h => h.1
  have hg : outSet h i j ≤ᵐ[volume] Ioi u := hout
  have h₁ : (∫ x in Ioi m, N h x i) ≤ (∫ x in inc h i j, N h x i) :=
    setIntegral_mono_set (n_int hh i).integrableOn
      (Eventually.of_forall fun _ => measureReal_nonneg) hs
  have h₂ : (∫ z in outSet h i j, (m:ℝ)-r-D h j z) ≤ (∫ z in Ioi u, (m:ℝ)-r-D h j z) :=
    setIntegral_mono_set ((integrable_const _).sub (d_int hh j)).integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (hd.mono fun _ h l => sub_nonneg.mpr (h l))) hg
  rw [integral_sub (integrable_const _) (d_int hh j).integrableOn,
    integral_sub (integrable_const _) (d_int hh j).integrableOn,
    setIntegral_const,smul_eq_mul,setIntegral_const,smul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (len_ae hs)
    (show 0 ≤ volume.real (outSet h i j)+(r:ℝ) from add_nonneg measureReal_nonneg r.2.1)
  unfold bid offer pay
  change 1-(m:ℝ)-volume.real (inc h i j) ≤ _
  rw [ResetData.length m] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

#print axioms approximate_weighted
end Layer
end Colouring.Continuum.Residual.Arms.Step
