module

public import TreeSplitFinal

@[expose] public section


/-! A13. A prefix longer than one width contains a second whole
block adjacent to the last. The statement only uses the almost
everywhere partition conditions, without counting endpoints. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Uniform

variable {p : Blocks} {l m : I} {w : ℝ} (a : Uniform p l w)
include a

lemma above_edge (hm : σ l < m)
    (ht : ∀ᵐ i, σ l < i → i < m → p.lo i = σ l ∧ p.hi i = m) :
    ∀ᵐ i, m < i → m ≤ p.lo i ∧ (p.hi i:ℝ) = (p.lo i:ℝ)+w := by
  filter_upwards [a.interior,a.same] with i hi hi' h
  obtain ⟨hl,_,hu,hw⟩ := hi (hm.trans h)
  refine ⟨?_,by linarith only [hw]⟩
  by_contra! h'
  obtain ⟨j,hj,hj',hj₁,hj₂⟩ := regular_between (p.lo i).2.1 (show (p.lo i:ℝ) < m from h')
    m.2.2 (ht.and (hi' (hm.trans h)))
  have he := (hj₂ hj (lt_trans (show j < m from hj') (h.trans hu))).2.symm.trans
    (hj₁ (lt_of_le_of_lt hl hj) hj').2
  exact h.not_ge (hu.le.trans_eq he)

theorem preceding (hm : σ l < m) (hm' : m < 1)
    (ht : ∀ᵐ i, σ l < i → i < m → p.lo i = σ l ∧ p.hi i = m) :
    ∃ r : I, m < r ∧ (r:ℝ) = (m:ℝ)+w ∧
      ∀ᵐ i, m < i → i < r → p.lo i = m ∧ p.hi i = r := by
  have ha := a.above_edge hm ht
  obtain ⟨i,hi,_,hi₀,hi₁⟩ := regular_between m.2.1 (show (m:ℝ)<1 from hm') le_rfl
    (ha.and a.interior)
  have he := hi₀ hi
  have h₀ : (m:ℝ)+w ≤ 1 := by
    linarith only [show (m:ℝ) ≤ p.lo i from he.1,he.2,(p.hi i).2.2]
  have hw : 0 < w := by
    obtain ⟨_,h₁,h₂,_⟩ := hi₁ (hm.trans hi)
    linarith only [he.2,show (p.lo i:ℝ) < p.hi i from h₁.trans h₂]
  let r : I := ⟨(m:ℝ)+w,add_nonneg m.2.1 hw.le,h₀⟩
  refine ⟨r,lt_add_of_pos_right _ hw,rfl,?_⟩
  filter_upwards [ha,a.interior,a.same] with x hx hx₁ hx₂ hy hy'
  obtain ⟨hl,hu⟩ := hx hy
  obtain ⟨_,hl',hu',_⟩ := hx₁ (hm.trans hy)
  have he' : p.lo x = m := by
    apply le_antisymm _ hl
    by_contra! hh
    obtain ⟨j,hj,hj',hj₀,hj₁,hj₂⟩ := regular_between m.2.1 (show (m:ℝ) < p.lo x from hh)
      (p.lo x).2.2 (ha.and (a.interior.and a.same))
    obtain ⟨hj₃,hj₄⟩ := hj₀ hj
    have hu₂ : r ≤ p.hi j := show (m:ℝ)+w ≤ p.hi j from by
      linarith only [show (m:ℝ) ≤ p.lo j from hj₃,hj₄]
    obtain ⟨z,hz,hz',hz₁,hz₂⟩ := regular_between (p.lo x).2.1 (show (p.lo x:ℝ) < x from hl')
      x.2.2 ((hx₂ (hm.trans hy)).and (hj₂ (hm.trans hj)))
    have hhj := (hj₁ (hm.trans hj)).2.1
    have hz₀ : z < x := hz'
    have h₁ := (hz₁ hz (hz₀.trans hu')).1
    have h₂ := (hz₂ (hhj.trans (lt_trans (show j < p.lo x from hj') hz))
      ((hz₀.trans hy').trans_le hu₂)).1
    exact (hhj.trans (show j < p.lo x from hj')).ne (h₂.symm.trans h₁)
  rw [he'] at hu
  exact ⟨he',Subtype.ext hu⟩

#print axioms preceding
end Colouring.Continuum.Strip.Uniform
