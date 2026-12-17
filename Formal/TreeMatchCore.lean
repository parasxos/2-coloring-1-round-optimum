module

public import TreeMatchLimit
public import SharpMatchIncrement

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}


def flag {α:Type} (X:Set α) := X.indicator (1:α→ℝ)
lemma flag_bd {α:Type} [MeasurableSpace α] {X:Set α} (h:MeasurableSet X) :
    Bounded (flag X):=Bounded.one.indicator h
lemma flag_mem {α:Type} {X:Set α} {x:α} (hx:x∈X) : flag X x=1:=indicator_of_mem hx _
lemma flag_off {α:Type} {X:Set α} {x:α} (hx:x∉X) : flag X x=0:=indicator_of_notMem hx _
lemma int_flag {α:Type} [MeasurableSpace α] {X:Set α} (h:MeasurableSet X)
    (ν:Measure α) [IsFiniteMeasure ν] :
    (∫ x,flag X x ∂ν)=ν.real X:=integral_indicator_one h

def validPair (μ:Measure I) (f:Rule) (L:ℝ) (H:Set Pair) (p:Pair) :=
    p∈H → inc μ f p=0 ∧ out μ f p=L

lemma valid_meas (μ:Measure I) [IsFiniteMeasure μ] (hf:Measurable f) (hH:MeasurableSet H) (L:ℝ) :
    MeasurableSet {p|validPair μ f L H p} :=
  hH.imp ((measurableSet_eq_fun (inc_bd hf μ).meas measurable_const).inter
    (measurableSet_eq_fun (out_bd hf μ).meas measurable_const))

structure Core (μ:Measure I) (f:Rule) (X:Set I) (H:Set Pair) (L D A:ℝ) : Prop where
  meas : Measurable f
  xmeas : MeasurableSet X
  hmeas : MeasurableSet H
  support : H⊆X ×ˢ Xᶜ
  size : μ.real univ=L
  gap : μ.real X=D
  count : (μ.prod μ).real H=D*(L-D)-A
  protect : ∀ᵐ p ∂μ.prod μ, validPair μ f L H p
  spare : ∃ z:I,0<z ∧ ∀ᵐ x ∂μ,z<x

def rowH (μ:Measure I) (H:Set Pair) (x:I):=∫ y,flag H (x,y) ∂μ
def colH (μ:Measure I) (H:Set Pair) (y:I):=∫ x,flag H (x,y) ∂μ

namespace Core
variable (a:Core μ f X H L D A)
include a
lemma row_int : (∫ x,rowH μ H x ∂μ)=D*(L-D)-A := by
  rw [←a.count,←int_flag a.hmeas _,integral_prod _ (integ (flag_bd a.hmeas) _)];rfl
lemma col_int : (∫ y,colH μ H y ∂μ)=D*(L-D)-A := by
  rw [←a.count,←int_flag a.hmeas _,integral_prod_symm _ (integ (flag_bd a.hmeas) _)];rfl

lemma col_zero (hx:x∈X) : colH μ H x=0 :=
  integral_eq_zero_of_ae (Eventually.of_forall fun _=>flag_off fun h=>(a.support h).2 hx)
lemma row_zero (hx:x∉X) : rowH μ H x=0 :=
  integral_eq_zero_of_ae (Eventually.of_forall fun _=>flag_off fun h=>hx (a.support h).1)

lemma x_int : (∫ x,flag X x ∂μ)=D:=(int_flag a.xmeas μ).trans a.gap
lemma h_int : (∫ p,flag H p ∂μ.prod μ)=D*(L-D)-A:=(int_flag a.hmeas _).trans a.count
lemma row_bd : Bounded (rowH μ H):=row (flag_bd a.hmeas) μ
lemma col_bd : Bounded (colH μ H):=row ((flag_bd a.hmeas).comp measurable_swap) μ

end Core

lemma fresh (hz:0<z) (he:∀ᵐ x ∂μ,z<x) (d:ℝ) :
    ∃ b:I,0<b ∧ ∀ᵐ x ∂add μ z d,b<x := by
  obtain ⟨b,hb,hb'⟩:=exists_between hz
  exact ⟨b,hb,ae_sum (he.mono fun _ h=>hb'.trans h) hb' d⟩

#print axioms Core.row_int

end Colouring.Continuum.Residual.Arms.Insert

