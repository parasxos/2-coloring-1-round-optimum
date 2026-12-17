module

public import TreeDialStrict

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Dial
open ZPlateau Strip Split Hessian PairStep
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}
variable {E B C J₀ A Y Z:Set I} {s:I}

/-! W14. In ambient parent ranks a move from a higher rank i to
a lower rank s adds incoming bits in B and removes outgoing bits in C.
The low interval A balances the perturbation on C. -/

structure Setup (h:Rule) (E B C A J₀:Set I) : Prop where
  meas : Measurable h
  opt : Optimal 0 h
  me : MeasurableSet E
  mb : MeasurableSet B
  mc : MeasurableSet C
  ma : MeasurableSet A
  pa : 0<volume.real A
  ej : E⊆J₀
  bj : B⊆J₀
  cj : C⊆J₀
  aj : Disjoint A J₀
  ce : Disjoint C E
  cb : Disjoint C B
  be : Disjoint B E
  price : ∃ ϕ:I→ℝ,∀ᵐ p:Pair,p.1∈B → p.2∈E → N h p.1 p.2=ϕ p.1
  low : ∀ᵐ v:T, (v.1∈A → v.2.1∈J₀ → h v≠true) ∧
                   (v.2.1∈J₀ → v.2.2∈A → h v≠true)
  top : ∀ᵐ v:T,v.1∈C → v.2.1∈E → v.2.2∈E → h v≠true
  after : ∀ᵐ v:T,v.1∈E → v.2.1∈E → v.2.2∈C → h v=true →
    incident h v<1 ∧ ∀ᵐ z:I,z∈C → h (v.2.1,v.2.2,z)≠true
  mono : ∀ᵐ s:I,s∈E → ∀ᵐ v:T,s<v.1 → v.1∈E → v.2.1∈E →
    h (s,v.2)≤h v ∧ (h (s,v.2)≠h v → v.2.2∈C)
  rev : ∀ᵐ s:I,s∈E → ∀ᵐ v:T,s<v.2.1 → v.2.1∈E → v.2.2∈E →
    h v≤h (v.1,s,v.2.2) ∧ (h (v.1,s,v.2.2)≠h v → v.1∈B)

def mark (C A:Set I) (x:I) := C.indicator (1:I→ℝ) x-
    volume.real C/volume.real A*A.indicator (1:I→ℝ) x

def SafePatch (h k:Rule) (Y Z B C:Set I) : Prop :=
  ∀ᵐ v:T,(h v≠true → k v=true → v.1∈B ∧ v.2.1∈Y ∧ v.2.2∈Z) ∧
    (h v=true → k v≠true → v.1∈Y ∧ v.2.1∈Z ∧ v.2.2∈C)

namespace Setup
variable (d:Setup h E B C A J₀)
include d
lemma mark_bd : Bounded (mark C A) :=
  (Bounded.one.indicator d.mc).sub ((Bounded.const _).mul (Bounded.one.indicator d.ma))

lemma mark_zero : (∫ z,mark C A z)=0 := by
  unfold mark
  rw [integral_sub (Bounded.one.indicator d.mc).int
    ((Bounded.one.indicator d.ma).int.const_mul _),integral_const_mul,
    integral_indicator_one d.mc,integral_indicator_one d.ma,div_mul_cancel₀ _ d.pa.ne',sub_self]

lemma atE {x:I} (hx:x∈E) : mark C A x=0 := by
  rw [mark,indicator_of_notMem (disjoint_left.mp d.ce.symm hx),
    indicator_of_notMem (disjoint_left.mp d.aj.symm (d.ej hx)),mul_zero,sub_zero]

lemma atB {x:I} (hx:x∈B) : mark C A x=0 := by
  rw [mark,indicator_of_notMem (disjoint_left.mp d.cb.symm hx),
    indicator_of_notMem (disjoint_left.mp d.aj.symm (d.bj hx)),mul_zero,sub_zero]

lemma atC {x:I} (hx:x∈C) : mark C A x=1 := by
  rw [mark,indicator_of_mem hx,indicator_of_notMem
    (disjoint_left.mp d.aj.symm (d.cj hx)),mul_zero,sub_zero,Pi.one_apply]

lemma nn {x:I} (hx:x∉A) : 0 ≤ mark C A x := by
  rw [mark,indicator_of_notMem hx,mul_zero,sub_zero]
  exact indicator_nonneg (fun _ _=>zero_le_one) _

#print axioms mark_zero
end Setup
end Colouring.Continuum.Dial
