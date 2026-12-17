module

public import StrictLiftBlend

@[expose] public section


/-! W11–W18. Split the six ordered placements using both orientations of the kernel. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (Law uniform)
open WeightedLayer (rise selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

lemma mat_const (hn:Law S ν) (ht:Law H θ) (x:ℝ) : matrix (fun _=>x) ν θ=x := by
  rw [matrix,Measure.volume_eq_prod,integral_mul_const,integral_prod_mul ν θ,hn.total,ht.total,one_mul,one_mul]

lemma mat_left (ht:Law H θ) (ν F:I→ℝ) :
    matrix (fun p=>F p.1) ν θ=Hessian.avg ν F := by
  have he:(fun p:Pair=>ν p.1*θ p.2*F p.1)=fun p =>(ν p.1*F p.1)*θ p.2:=by funext p;ring
  rw [matrix,he,Measure.volume_eq_prod,integral_prod_mul (fun x=>ν x*F x) θ,ht.total,mul_one];rfl

lemma mat_lower (hn:Law S ν) (ht:Law H θ) (hV:Bounded V) (hF:Bounded F)
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈H→F p.1≤V p) :
    Hessian.avg ν F ≤ matrix V ν θ := by
  rw [←mat_left ht ν F]
  exact hn.compare ht (hF.comp measurable_fst).int hV.int he

lemma mat_upper (hn:Law S ν) (ht:Law H θ) (hV:Bounded V) (hF:Bounded F)
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈H→V p≤F p.1) :
    matrix V ν θ ≤ Hessian.avg ν F := by
  rw [←mat_left ht ν F]
  exact hn.compare ht hV.int (hF.comp measurable_fst).int he

lemma mat_eq (hn:Law S ν) (ht:Law H θ)
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈H→V p=F p.1) :
    matrix V ν θ=Hessian.avg ν F := by
  rw [←mat_left ht ν F]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  by_cases hs:p.1∈S
  · by_cases hh:p.2∈H
    · rw [hp hs hh]
    simp [ht.supp _ hh]
  simp [hn.supp _ hs]

lemma mat_fixed (hn:Law S ν) (ht:Law H θ) (x:ℝ)
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈H→V p=x) :
    matrix V ν θ=x := by
  rw [mat_eq hn ht (F:=fun _ => x) he,Hessian.avg_const,hn.total,one_mul]

lemma mat_add {U:Pair→ℝ} (hn:Bounded ν) (ht:Bounded θ) (hV:Bounded V) (hU:Bounded U) :
    matrix (fun p=>V p+U p) ν θ=matrix V ν θ+matrix U ν θ := by
  rw [matrix,matrix,matrix,←integral_add (matrix_int hV hn ht) (matrix_int hU hn ht)]
  simp only [mul_add]

lemma mat_exchange (hn:Bounded ν) (ht:Bounded θ) (hV:Bounded V) :
    matrix V ν θ+matrix V θ ν=matrix (fun p=>V p+V p.swap) ν θ := by
  rw [mat_swap V θ ν,mat_add hn ht hV (hV.comp measurable_swap)]

lemma mat_self (ht:Law H θ) (hf:Measurable f) (r:I) :
    matrix (self f r) θ θ=matrix (kernel f r) θ θ+2*Hessian.avg θ (Hessian.m₁ f) := by
  unfold self
  erw [mat_add ht.bd ht.bd (kernel_bd hf r) (((Bounded.const 2).mul (Hessian.m₁_bd hf)).comp measurable_fst),
    mat_left ht θ (fun x=>2*Hessian.m₁ f x),Hessian.avg_smul]

lemma mat_bridge (ht:Law H θ) (hn:Bounded ν) (hf:Measurable f) (r:I) :
    matrix (bridge f r) ν θ=matrix (kernel f r) ν θ+matrix (kernel f r) θ ν+2*Hessian.avg ν (Hessian.m₁ f) := by
  unfold bridge
  have hk:=kernel_bd hf r
  erw [mat_add hn ht.bd (hk.add (hk.comp measurable_swap))
    (((Bounded.const 2).mul (Hessian.m₁_bd hf)).comp measurable_fst),
    mat_left ht ν (fun x=>2*Hessian.m₁ f x),Hessian.avg_smul,mat_exchange hn ht.bd hk]

lemma bill_blend (hn:Bounded ν) (hr:Bounded ρ) (ht:Law H θ) (hf:Measurable f) (r:I) (A B:ℝ) :
    bill f r 2 (blend ν ρ θ A B)=
    A^2*matrix (kernel f r) ν ν+B^2*matrix (kernel f r) ρ ρ+matrix (self f r) θ θ+
    A*B*matrix (fun p=>kernel f r p+kernel f r p.swap) ρ ν+
    A*matrix (bridge f r) ν θ+B*matrix (bridge f r) ρ θ := by
  rw [bill,blend_squared hn hr ht.bd (kernel_bd hf r),
    blend_avg hn hr ht.bd (Hessian.m₁_bd hf),mat_self ht hf,mat_bridge ht hn hf,
    mat_bridge ht hr hf,←mat_exchange hr hn (kernel_bd hf r)]
  ring

#print axioms bill_blend

end Colouring.Continuum.Residual.Arms.Lift
