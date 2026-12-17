module

public import Colouring.Common

@[expose] public section


noncomputable section
namespace Colouring
open Finset
variable {n : ℕ}
abbrev Quad (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
abbrev Four (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def total (q : Quad n) := ∑ a, ∑ b, ∑ c, ∑ d, q a b c d

theorem total_le {q r : Quad n} (h : ∀ a b c d, q a b c d ≤ r a b c d) :
    total q ≤ total r := by
  unfold total
  repeat' refine sum_le_sum (fun _ _ => ?_)
  apply h

theorem total_add (q r : Quad n) :
    total (fun a b c d => q a b c d + r a b c d) = total q + total r := by
  simp only [total, sum_add_distrib]

theorem total_sub (q r : Quad n) :
    total (fun a b c d => q a b c d - r a b c d) = total q - total r := by
  simp only [total, sum_sub_distrib]

theorem total_mul (k : ℝ) (q : Quad n) :
    total (fun a b c d => k * q a b c d) = k * total q := by
  simp only [total, mul_sum]

theorem total_one : total (fun (_ _ _ _ : Fin n) => 1) = (n:ℝ)^4 := by
  simp [total]; ring

theorem total_map (q : Quad n) (t u : Four n → Four n)
    (ht : Function.LeftInverse u t) (hu : Function.RightInverse u t) :
    total (fun a b c d =>
      let p := t (a,b,c,d)
      q p.1 p.2.1 p.2.2.1 p.2.2.2) = total q := by
  let e : Equiv.Perm (Four n) := ⟨t, u, ht, hu⟩
  have H := Equiv.sum_comp e (fun p => q p.1 p.2.1 p.2.2.1 p.2.2.2)
  simpa only [total, Four, Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using H

def chain4 (a b c d : Fin n) := a < b ∧ b < c ∧ c < d
instance (a b c d : Fin n) : Decidable (chain4 a b c d) := by unfold chain4; infer_instance

def inc4 : Quad n := fun a b c d => if chain4 a b c d then 1 else 0
def shell4 : Quad n := fun a b c d => if chain4 a b c d ∧ d < a.rev then 1 else 0
def rise (x y : Bool) : ℝ := if x = false ∧ y = true then 1 else 0
def agree (x y : Bool) : ℝ := if x = y then 1 else 0
def base (f : Rule n) : Rule n := fun a b c =>
  if b < a ∧ b < c then true else if a < b ∧ c < b then false else f a b c
def pairCost (f : Rule n) : Quad n := fun a b c d => agree (f a b c) (f b c d)
def ascend (f : Rule n) : Quad n := fun a b c d =>
  if chain4 a b c d then rise (f a b c) (f b c d) else 0
def reverseRule (f : Rule n) : Rule n := fun a b c => f c b a
def dual (f : Rule n) : Rule n := fun a b c => !(f a.rev b.rev c.rev)
def cross (f : Rule n) : Quad n := fun a b c d =>
  if chain4 a b c d ∧ d < a.rev then rise (dual f c d a.rev) (f a b c) else 0
end Colouring
