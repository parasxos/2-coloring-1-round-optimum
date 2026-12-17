module

public import TreeMatchCore

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}


def freshX (X:Set I) (z:I) := X \ {z}
def freshH (X:Set I) (H:Set Pair) (z:I) :=
  {p:Pair|p.1≠z ∧ ((p.2=z ∧ p.1∈X) ∨ (p.2≠z ∧ p∈H))}

def high (f:Rule) (X:Set I) (H:Set Pair) (z:I) : Rule := fun p=>
  if p.2.2=z then
    if (p.1,p.2.1)∈freshH X H z then true else false
  else if p.2.1=z then true else if p.1=z then false else f p

lemma high_bit (p:Pair) : W (high f X H z) p.1 p.2 z=flag (freshH X H z) p := by
  by_cases h:p∈freshH X H z
  · rw [flag_mem h];exact W_true (by simp [high,h])
  rw [flag_off h];exact W_false (by simp [high,h])

lemma eq_flag {α:Type} {X Y:Set α} {x:α} (h:x∈X↔x∈Y) : flag X x=flag Y x := by
  simp [flag,indicator,h]

namespace Core
variable (a:Core μ f X H L D A)
include a
lemma fresh_meas (z:I) : MeasurableSet (freshH X H z) :=
  (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (((measurableSet_eq_fun measurable_snd measurable_const).inter
      (a.xmeas.preimage measurable_fst)).union
        ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter a.hmeas))

lemma high_meas (z:I) : Measurable (high f X H z) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
    (Measurable.ite ((a.fresh_meas z).preimage (measurable_fst.prodMk measurable_snd.fst))
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      measurable_const (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const a.meas))

lemma fresh_support (z:I) : freshH X H z ⊆ freshX X z ×ˢ (freshX X z)ᶜ := by
  rintro p ⟨h,h'|h'⟩
  · exact ⟨⟨h'.2,h⟩,fun e=>e.2 h'.1⟩
  exact ⟨⟨(a.support h'.2).1,h⟩,fun e=>(a.support h'.2).2 e.1⟩

variable (he:∀ᵐ x ∂μ,x≠z) (hd:0≤d)
include he hd

lemma fresh_count : ((add μ z d).prod (add μ z d)).real (freshH X H z)=D*(L+d-D)-A := by
  have hm:=a.fresh_meas z
  have h₁ : ∀ᵐ p ∂μ.prod μ,flag (freshH X H z) p=flag H p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,Measure.quasiMeasurePreserving_snd.ae he] with p hx hy
    exact eq_flag (by simp [freshH,hx,hy])
  have h₂ : ∀ᵐ x ∂μ,flag (freshH X H z) (x,z)=flag X x := by
    filter_upwards [he] with x hx
    simp [freshH,flag,indicator,hx]
  have h₃ (x:I): flag (freshH X H z) (z,x)=0:=flag_off fun h=>h.1 rfl
  rw [←int_flag hm,add_pair (flag_bd hm) μ z hd,integral_congr_ae h₁,integral_congr_ae h₂,
    a.h_int,a.x_int]
  simp_rw [h₃,integral_zero]
  ring

lemma fresh_gap : (add μ z d).real (freshX X z)=D := by
  have hm : MeasurableSet (freshX X z) := a.xmeas.diff (measurableSet_singleton z)
  have he':∀ᵐ x ∂μ,flag (freshX X z) x=flag X x :=
    he.mono fun _ h=>eq_flag (by simp [freshX,h])
  rw [←int_flag hm,add_int (flag_bd hm) μ z hd,integral_congr_ae he',a.x_int,
    flag_off (show z∉freshX X z from fun h=>h.2 rfl),mul_zero,add_zero]

end Core
#print axioms Core.fresh_count

end Colouring.Continuum.Residual.Arms.Insert

