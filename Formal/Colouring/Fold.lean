module

public import Colouring.Quad

@[expose] public section


namespace Colouring
noncomputable section
open Finset
variable {n : ℕ}

def internal (f : Rule n) : Quad n := fun a b c d =>
  if chain4 a b c d ∧ d<a.rev then
    rise (f a b c) (f b c d) + rise (f b c d) (f c d a.rev)
  else 0

private def first (f : Rule n) : Quad n := fun a b c d =>
  if chain4 a b c d ∧ d<a.rev then rise (f a b c) (f b c d) else 0

private def second (f : Rule n) : Quad n := fun a b c d =>
  if chain4 a b c d ∧ d<a.rev then rise (f b c d) (f c d a.rev) else 0

private def tie (a _ _ d : Fin n) : ℝ := if d=a.rev then 1 else 0

private theorem rise_range (x y : Bool) : 0 ≤ rise x y ∧ rise x y ≤ 1 := by
  simp only [rise]; split <;> norm_num

private theorem fold_each (f : Rule n) (a b c d : Fin n) :
    ascend f a b c d ≤ (first f a b c d + second f d.rev a b c) + tie a b c d := by
  by_cases h : chain4 a b c d
  · rcases lt_trichotomy d a.rev with hl|ht|hr
    · have hnot : ¬(chain4 d.rev a b c ∧ c<d.rev.rev) := by
        intro ⟨hb,_⟩
        exact (lt_asymm hl) (Fin.rev_lt_iff.mp hb.1)
      rw [ascend,if_pos h,first,if_pos (And.intro h hl),second,if_neg hnot,tie,if_neg hl.ne]
      simp
    · have hnot : ¬(chain4 d.rev a b c ∧ c<d.rev.rev) := by
        intro ⟨hb,_⟩
        exact (Fin.rev_lt_iff.mp hb.1).ne' ht
      have hn : ¬(chain4 a b c d ∧ d<a.rev) := fun hx => hx.2.ne ht
      rw [ascend,if_pos h,first,if_neg hn,second,if_neg hnot,tie,if_pos ht]
      simpa only [zero_add] using (rise_range (f a b c) (f b c d)).2
    · have hb : chain4 d.rev a b c ∧ c<d.rev.rev :=
        ⟨⟨Fin.rev_lt_iff.mpr hr,h.1,h.2.1⟩,by simpa using h.2.2⟩
      have hn : ¬(chain4 a b c d ∧ d<a.rev) := fun hx => (lt_asymm hr) hx.2
      rw [ascend,if_pos h,first,if_neg hn,second,if_pos hb,tie,if_neg hr.ne']
      simp
  · have f₁ : 0 ≤ first f a b c d := by unfold first; split; exact (rise_range ..).1; norm_num
    have f₂ : 0 ≤ second f d.rev a b c := by unfold second; split; exact (rise_range ..).1; norm_num
    have t : 0 ≤ tie a b c d := by unfold tie; split <;> norm_num
    simp [ascend,h]; linarith

set_option maxHeartbeats 200000 in
theorem folding (f : Rule n) :
    total (ascend f) ≤ total (internal f) + (n:ℝ)^3 := by
  let shifted : Quad n := fun a b c d => second f d.rev a b c
  let scores : Quad n := fun a b c d => first f a b c d + shifted a b c d
  have H : total (ascend f) ≤ total (fun a b c d => scores a b c d + tie a b c d) :=
    total_le (q := ascend f) (r := fun a b c d => scores a b c d + tie a b c d) (fold_each f)
  have changeSecond : total (fun a b c d : Fin n => second f d.rev a b c) = total (second f) :=
    total_map (second f) (fun ⟨a,b,c,d⟩ => (d.rev,a,b,c)) (fun ⟨a,b,c,d⟩ => (b,c,d,a.rev))
      (by rintro ⟨a,b,c,d⟩; simp) (by rintro ⟨a,b,c,d⟩; simp)
  have i : internal f = fun a b c d => first f a b c d + second f a b c d := by
    funext a b c d
    unfold internal first second
    by_cases h : chain4 a b c d ∧ d < a.rev
    · rw [if_pos h,if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,if_neg h,zero_add]
  have t : total (@tie n) = (n:ℝ)^3 := by simp [total,tie]; ring
  have hs : total scores = total (first f) + total (second f) :=
    (total_add (first f) shifted).trans (congrArg (fun x => total (first f) + x) changeSecond)
  calc
    total (ascend f) ≤ _ := H
    _ = total scores + total (@tie n) := total_add scores tie
    _ = (total (first f) + total (second f)) + (n:ℝ)^3 := by rw [hs,t]
    _ = total (internal f) + (n:ℝ)^3 := by rw [i,total_add (first f) (second f)]

private theorem rise_compl (x y : Bool) : rise (!x) (!y) = rise y x := by
  cases x <;> cases y <;> norm_num [rise]

theorem reverse_ascend (f : Rule n) :
    total (ascend (reverseRule f)) = total (ascend (dual f)) := by
  let t : Four n → Four n := fun ⟨a,b,c,d⟩ => (d.rev,c.rev,b.rev,a.rev)
  have inv : Function.LeftInverse t t := by rintro ⟨a,b,c,d⟩; simp [t]
  have h := total_map (ascend (dual f)) t t inv inv
  calc
    total (ascend (reverseRule f)) = total (fun a b c d : Fin n =>
        ascend (dual f) d.rev c.rev b.rev a.rev) := by
      apply congrArg total
      funext a b c d
      have hh : chain4 d.rev c.rev b.rev a.rev ↔ chain4 a b c d := by
        unfold chain4; simp only [Fin.rev_lt_rev]; tauto
      by_cases hab : chain4 a b c d
      · rw [ascend,ascend,if_pos hab,if_pos (hh.2 hab)]
        simp only [reverseRule,dual,Fin.rev_rev,rise_compl]
      · rw [ascend,ascend,if_neg hab,if_neg (fun ht => hab (hh.1 ht))]
    _ = _ := h

end
end Colouring
