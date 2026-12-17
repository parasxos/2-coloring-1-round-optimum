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


/-! Iterated extension. At every strip the old label law is retained
and the new atom is fresh. The final low atom is added only once. -/
variable {k:ℝ}

def growth (K t D A d x:ℝ) :=
  -x*(t*A+x*A/2+K*D^2/4)+x*d*((K*D-A)/2-K*d/3)

def Realised (k t D A V x:ℝ) : Prop :=
  ∃ (μ:Measure I) (_:IsFiniteMeasure μ) (f:Rule) (X:Set I) (H:Set Pair),
    Core μ f X H (k-t+x) D A ∧
    price μ f (k-2*t)+lower (k+2*x) (t+x) D A-Localize.Match.base (k+2*x) (k-2*t-D)=V

lemma realise_succ {V x:ℝ} (h:Realised k t D A V x) (hd:0≤d) :
    Realised k t D A (V+(growth (k-2*t-D) t D A d (x+d)-growth (k-2*t-D) t D A d x)) (x+d) := by
  obtain ⟨μ,hμ,f,X,H,a,hv⟩:=h
  obtain ⟨z,hz,he⟩:=a.spare
  have hn:=he.mono fun _ h=>h.ne'
  refine ⟨add μ z d,inferInstance,high f X H z,freshX X z,freshH X H z,?_,?_⟩
  · rw [←add_assoc]
    exact a.grow hn hd hz he
  rw [a.high_cost hn hd,mul_add 2,←add_assoc k,←add_assoc t]
  have hi:=increment k t D A x d
  dsimp only at hi
  unfold growth
  linarith only [hi,hv]

theorem realise (a:Core μ f X H (k-t) D A) (hd:0≤d) (n:ℕ) :
    let x:=(n:ℝ)*d
    Realised k t D A (price μ f (k-2*t)+lower k t D A-Localize.Match.base k (k-2*t-D)+
      growth (k-2*t-D) t D A d x) x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,growth,neg_zero,mul_zero,add_zero]
    exact ⟨μ,inferInstance,f,X,H,by simpa using a,by simp⟩
  | succ n ih =>
    dsimp only
    rw [Nat.cast_succ,add_mul,one_mul]
    have h:=realise_succ ih hd
    rw [add_assoc,add_sub_cancel] at h
    exact h

theorem upper_growth {g:Rule} (b:Selected g) (a:Core μ f X H (k-t) D A) (ht:0≤t)
    (hd:0≤d) (n:ℕ) :
    let x:=(n:ℝ)*d
    price μ f (k-2*t)+lower k t D A-Localize.Match.base k (k-2*t-D)+growth (k-2*t-D) t D A d x ≤
      ((3+Sharp.κ₀)/8)*(k+2*x)^4-Localize.Match.base (k+2*x) (k-2*t-D) := by
  intro x
  obtain ⟨ν,hν,f',X',H',h,hv⟩:=realise a hd n
  have hy:0≤x:=mul_nonneg (Nat.cast_nonneg _) hd
  have he:=h.cap (add_nonneg ht hy) b
  rw [show k-t+x-(t+x)=k-2*t by ring, show k-t+x+(t+x)=k+2*x by ring] at he
  rw [← hv]
  exact sub_le_sub_right he _

#print axioms upper_growth

end Colouring.Continuum.Residual.Arms.Insert

