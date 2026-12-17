module

public import TreeMatchHighRows

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}

namespace Core
variable (a:Core μ f X H L D A) (he:∀ᵐ x ∂μ,x≠z) (hd:0≤d)
include a he hd


lemma grow (hz:0<z) (hz':∀ᵐ x ∂μ,z<x) :
    Core (add μ z d) (high f X H z) (freshX X z) (freshH X H z) (L+d) D A := by
  refine ⟨a.high_meas _,a.xmeas.diff (measurableSet_singleton _),a.fresh_meas _,a.fresh_support _,
    (mass_add μ z hd).trans (congrArg (·+d) a.size),a.fresh_gap he hd,
    a.fresh_count he hd,?_,fresh hz hz' d⟩
  refine ae_sum_pair (valid_meas _ (a.high_meas _) (a.fresh_meas _) _) ?_ ?_ ?_ ?_ _
  · filter_upwards [a.protect,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with p hp hx hy h
    obtain ⟨hu,hv⟩:=a.high_old he hd hx hy
    have hh:p∈H:=(h.2.resolve_left (fun h=>hy h.1)).2
    rw [hu,hv,(hp hh).1,(hp hh).2,flag_mem hh,mul_one]
    exact ⟨rfl,rfl⟩
  · filter_upwards [he] with x hx h
    obtain ⟨hu,hv⟩:=a.high_next he hd hx
    have hh:x∈X:=(h.2.resolve_right (fun h=>h.1 rfl)).2
    rw [hu,hv,a.col_zero hh,flag_mem hh,mul_one]
    exact ⟨rfl,rfl⟩
  · exact Eventually.of_forall fun _ h=>(h.1 rfl).elim
  exact fun h=>(h.1 rfl).elim

lemma high_cost (K:ℝ) :
    price (add μ z d) (high f X H z) K=
      price μ f K + d*L*(L+d)*K + d*(D*(L+d-D)-A)*(K-L) := by
  let G:=cell (add μ z d) (high f X H z) K
  have h₀:∀ᵐ p ∂μ.prod μ,G p=cell μ f K p := by
    filter_upwards [a.protect,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with p hp hx hy
    obtain ⟨hu,hv⟩:=a.high_old he hd hx hy
    unfold G cell
    rw [hu,hv]
    by_cases h:p∈H
    · rw [(hp h).1,zero_mul,zero_mul]
    rw [flag_off h,mul_zero,add_zero]
  have h₁:∀ᵐ x ∂μ,G (x,z)=colH μ H x*(K-L) := by
    filter_upwards [he] with x hx
    obtain ⟨hu,hv⟩:=a.high_next he hd hx
    unfold G cell
    rw [hu,hv]
    by_cases h:x∈X
    · rw [a.col_zero h,zero_mul,zero_mul]
    rw [flag_off h,mul_zero,add_zero]
  have h₂:∀ᵐ x ∂μ,G (z,x)=(L+d)*K := by
    filter_upwards [he] with x hx
    obtain ⟨hu,hv⟩:=a.high_prev he hd hx
    unfold G cell
    rw [hu,hv,sub_zero]
  have h₃:G (z,z)=D*(K-L):=by
    obtain ⟨hu,hv⟩:=a.high_same he hd
    unfold G cell;rw [hu,hv]
  change (∫ p,G p ∂(add μ z d).prod (add μ z d))=_
  have hG:Bounded G:=cell_bd (a.high_meas _) _ _
  rw [add_pair hG μ z hd,integral_congr_ae h₀,integral_congr_ae h₁,integral_congr_ae h₂,h₃,
    integral_mul_const,a.col_int,integral_const,smul_eq_mul,a.size]
  unfold price;ring

end Core
#print axioms Core.grow
#print axioms Core.high_cost

end Colouring.Continuum.Residual.Arms.Insert

