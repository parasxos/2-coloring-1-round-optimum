module

public import TreeMatchLowCost

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}

open Localize.Match (base lower increment)


lemma times {α:Type} [MeasurableSpace α] {ν:Measure α} (F:α→ℝ) (hd:0≤d) :
    (∫ x,F x ∂d.toNNReal • ν)=d*(∫ x,F x ∂ν) := by
  rw [integral_smul_nnreal_measure]
  change (d.toNNReal:ℝ)*_=_
  rw [Real.coe_toNNReal _ hd]

lemma mass_scale {α:Type} [MeasurableSpace α] (ν:Measure α) (S:Set α) (hd:0≤d) :
    (d.toNNReal • ν).real S=d*ν.real S := by
  rw [measureReal_nnreal_smul_apply,Real.coe_toNNReal _ hd]

lemma cell_scale (μ:Measure I) (f:Rule) (K:ℝ) (hd:0≤d) (p:Pair) :
    cell (d.toNNReal • μ) f (d*K) p=d^2*cell μ f K p := by
  simp only [cell,inc,out,times _ hd]
  ring

lemma price_scale (μ:Measure I) [IsFiniteMeasure μ] (f:Rule) (K:ℝ) (hd:0≤d) :
    price (d.toNNReal • μ) f (d*K)=d^4*price μ f K := by
  rw [price,Measure.prod_smul_left,Measure.prod_smul_right,times _ hd,times _ hd]
  simp_rw [cell_scale _ _ _ hd]
  rw [integral_const_mul,price]
  ring

theorem Core.scale (a:Core μ f X H L D A) (hd:0≤d) :
    Core (d.toNNReal • μ) f X H (d*L) (d*D) (d^2*A) := by
  refine ⟨a.meas,a.xmeas,a.hmeas,a.support,?_,?_,?_,?_,?_⟩
  · rw [mass_scale _ _ hd,a.size]
  · rw [mass_scale _ _ hd,a.gap]
  · rw [Measure.prod_smul_left,Measure.prod_smul_right,mass_scale _ _ hd,
      mass_scale _ _ hd,a.count];ring
  · rw [Measure.prod_smul_left,Measure.prod_smul_right]
    apply Measure.ae_smul_measure
    apply Measure.ae_smul_measure
    filter_upwards [a.protect] with p hp h
    obtain ⟨h₁,h₂⟩:=hp h
    simp only [inc,out] at h₁ h₂ ⊢
    rw [times _ hd,times _ hd,h₁,h₂,mul_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨z,hz,hz'⟩:=a.spare
  exact ⟨z,hz,Measure.ae_smul_measure hz' _⟩

#print axioms Core.scale
#print axioms price_scale

end Colouring.Continuum.Residual.Arms.Insert

