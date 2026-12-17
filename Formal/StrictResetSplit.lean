module

public import StrictResetHit

@[expose] public section


/-! A09. Split at the infimum of positive columns, then apply (10) across the remaining rectangle. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


structure Split (g : Rule) (l r : I) : Prop where
  start : σ (lowerCut (flipOuter g)) ≤ r
  stop : r<σ l
  safe : ∀ j:I, r<j → j<σ l → Safe g (σ l) j
  empty : ∀ j:I, lowerCut g<j → j<r → ¬ Hit g l j

theorem make_split (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (z : Zone f g l) (d : Tail g (rm f) l) : ∃ r:I, Split g l r := by
  let S := {j:I | lowerCut g<j ∧ j<σ l ∧ Hit g l j}
  obtain ⟨j,hj,hj',hj''⟩ := d.hole
  have he : j∈S := ⟨hj,hj',hj''⟩
  refine ⟨sInf S,le_sInf ?_,(sInf_le he).trans_lt hj',?_,?_⟩
  · intro j h
    exact h.2.2.boundary a b z d h.1
  · intro w hw hw'
    by_contra hn
    apply hw.not_ge
    apply le_sInf
    intro k hk
    exact le_of_not_gt fun h' => hn (hk.2.2.safe a b z d hk.1 h' hw'.le)
  · intro k hk hk' h
    exact hk'.not_ge (sInf_le (show k ∈ S from ⟨hk,hk'.trans_le (sInf_le he) |>.trans hj',h⟩))

def Active (g : Rule) (l r j : I) := ∃ x:I, lowerCut g<x ∧ x<σ l ∧
  ∃ i:I, r < i ∧ i<σ l ∧ g (x,i,j)=true

namespace Split
variable (c : Split g l r) (z : Zone f g l) (a : Endpoint f g e X s m)
    (b : Prefix f g h l p)
include c z

lemma high : lowerCut g<r := z.less'.trans_le c.start

lemma active (hj : r<j) (hj' : j<σ l) : Active g l r j := by
  obtain ⟨i,hi,hi'⟩ := exists_between c.stop
  have hh := c.high z
  exact ⟨r,hh,c.stop,i,hi,hi',c.safe j hj hj' r (z.clean_high c.start) i (hh.trans hi) hi'⟩

include a b
lemma active_safe (hj : lowerCut g<j) (ha : Active g l r j) (hw : j<w) (hw' : w<σ l) :
    Safe g r w := by
  obtain ⟨x,hx,hx',u,hu,hu',h₀⟩ := ha
  obtain ⟨i,hi,hi',he,hh⟩ := choose_rank hu
    ((ae_fwd (b.entries a z)).and (b.covered a z))
  obtain ⟨k,hk,hk',hk₀⟩ := choose_rank hw he
  have hil := hi'.trans hu'
  have e := hk₀ (c.start.trans_lt hi) hil (hj.trans hk) (hk'.trans hw')
  have hc := hh ((c.high z).trans hi) hil (σ l) le_rfl (c.safe i hi hil)
  have he := e.promote z a.flat.alt
    (Bool.le_iff_imp.mp (a.flat.alt le_rfl hi'.le hk.le) h₀) le_rfl hc
    (by linarith only [show (x:ℝ)<(σ l:ℝ) from hx'])
  intro x hx y _ hy
  exact Bool.le_iff_imp.mp (a.flat.alt le_rfl (hy.trans hi).le hk'.le) (he.2 x hx)

lemma triangle (ha : ∀ j:I, σ (firstLow f)<j → j<σ l → Active g l r j) :
    SpikeTriangle g h (spikeTarget f) := by
  have hp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.residual,b.upper_pin a,b.earlier a,hp.quasiMeasurePreserving.ae
    (volume.ae_ne (σ l)),measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v he hu ho hj hi hx hy hz ht
  have h₁ : lowerCut g < v.1 := show q g < (v.1:ℝ) by linarith only [hx]
  have h₂ : σ (firstLow f)<v.2.2 := show 1-(firstLow f:ℝ)<(v.2.2:ℝ) from
    lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) ht
  rcases lt_or_gt_of_ne hj with hj|hj
  · have h₃ := hz.trans hj
    rcases lt_or_gt_of_ne hi with hi|hi
    · rw [he hi h₃ hj]
      rcases lt_or_ge r v.2.2 with hr|hr
      · exact c.safe _ hr hj _ hx _ hy h₃
      obtain ⟨k,hk,hk'⟩ := exists_between h₂
      have hh := (z.less'.trans_le (unitInterval.symm_le_symm.mpr z.low)).trans hk
      exact c.active_safe z a b hh (ha k hk (hk'.trans hj)) hk' hj _ hx _ hy (hz.trans_le hr)
    exact hu hi hy h₃ (hy.trans hz)
  exact ho h₁ hy hz hj

end Split
#print axioms Split.triangle

end Colouring.Continuum.Strip
