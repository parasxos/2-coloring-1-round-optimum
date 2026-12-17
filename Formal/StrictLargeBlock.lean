module

public import StrictLargeBase

@[expose] public section


/-! A12. A uniform partition admits a next block at every internal boundary. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable {d : I}

def Boundary (p : Blocks) (l d : I) := ∀ᵐ i, σ l < i → i < d → p.hi i ≤ d

structure Slab (p : Blocks) (l d r : I) : Prop where
  low : σ l ≤ d
  span : d < r
  clean : Boundary p l d
  on : ∀ᵐ i, d < i → i < r → p.lo i = d ∧ p.hi i = r

lemma Slab.next (h : Slab p l d r) : Boundary p l r := by
  filter_upwards [h.clean,h.on,volume.ae_ne d] with i hi he hn hl hr
  rcases lt_or_gt_of_ne hn with hv|hv
  · exact (hi hl hv).trans h.span.le
  exact (he hv hr).2.le

private lemma above {w : ℝ} (k : Uniform p l w) (hd : σ l ≤ d) (he : Boundary p l d) :
    ∀ᵐ i, d < i → d ≤ p.lo i := by
  filter_upwards [k.interior,k.same] with i hi hs h
  have hh := hd.trans_lt h
  obtain ⟨hl,_,hr,_⟩ := hi hh
  by_contra! hh'
  obtain ⟨j,hj,hj',hu,hv⟩ := regular_between (p.lo i).2.1 (show (p.lo i:ℝ)<d from hh') d.2.2
    ((hs hh).and he)
  have e := hv (hl.trans_lt hj) hj'
  rw [(hu hj ((show j<d from hj').trans (h.trans hr))).2] at e
  exact e.not_gt (h.trans hr)

theorem next_block {w : ℝ} (k : Uniform p l w) (hd : σ l ≤ d)
    (he : Boundary p l d) (hr : d < 1) :
    ∃ r : I, Slab p l d r ∧ (r:ℝ)-d = w := by
  have hu := above k hd he
  obtain ⟨i,hi,_,h₁,h₂⟩ := regular_between d.2.1 (show (d:ℝ)<1 from hr) le_rfl
    (k.interior.and hu)
  obtain ⟨_,_,_,hw⟩ := h₁ (hd.trans_lt hi)
  have hp : (d:ℝ)+w ≤ 1 := by
    linarith only [hw,show (d:ℝ)≤p.lo i from h₂ hi,(p.hi i).2.2]
  have hw' : 0<w := sub_pos.mpr
    (show (p.lo i:ℝ)<p.hi i from (h₁ (hd.trans_lt hi)).2.1.trans
      (h₁ (hd.trans_lt hi)).2.2.1) |>.trans_eq hw
  let r : I := ⟨(d:ℝ)+w,add_nonneg d.2.1 hw'.le,hp⟩
  refine ⟨r,⟨hd,show (d:ℝ)<(d:ℝ)+w from lt_add_of_pos_right _ hw',he,?_⟩,
    show (d:ℝ)+w-(d:ℝ)=w by ring⟩
  filter_upwards [k.interior,k.same,hu] with x hx hs hl hx₀ hx₁
  have hx' := hd.trans_lt hx₀
  obtain ⟨_,hxl,hxr,hxe⟩ := hx hx'
  have heq : p.lo x = d := by
    refine le_antisymm ?_ (hl hx₀)
    by_contra! hh
    obtain ⟨j,hj,hj',hju,hjv,hjw⟩ := regular_between d.2.1 (show (d:ℝ)<p.lo x from hh)
      (p.lo x).2.2 (k.interior.and (k.same.and hu))
    have hj₀ := hd.trans_lt (show d<j from hj)
    obtain ⟨_,hjl,_,hje⟩ := hju hj₀
    have hrj : x < p.hi j := by
      change (x:ℝ)<p.hi j
      linarith only [hje,show (d:ℝ)≤p.lo j from hjw hj,show (x:ℝ)<(d:ℝ)+w from hx₁]
    obtain ⟨z,hz,hz',h₃,h₄⟩ := regular_between (p.lo x).2.1 (show (p.lo x:ℝ)<x from hxl)
      x.2.2 ((hs hx').and (hjv hj₀))
    have hzx : z<x := hz'
    have h₅ := hjl.trans (show j<p.lo x from hj')
    exact h₅.ne ((h₄ (h₅.trans hz) (hzx.trans hrj)).1.symm.trans (h₃ hz (hzx.trans hxr)).1)
  rw [heq] at hxe
  exact ⟨heq,Subtype.ext (show (p.hi x:ℝ)=(d:ℝ)+w by linarith only [hxe])⟩

#print axioms next_block

end Colouring.Continuum.Large
