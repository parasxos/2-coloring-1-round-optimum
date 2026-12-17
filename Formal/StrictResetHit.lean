module

public import StrictResetWitness
public import TreeStripEarly

@[expose] public section


/-! A09. A positive incoming trace fills every clean first coordinate above the witnessed column. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


def Hit (g : Rule) (l j : I) := ∃ x:I, lowerCut g<x ∧ x<σ l ∧
  ∀ i:I, lowerCut g < i → i<σ l → g (x,i,j)=true

theorem near_end (a : Endpoint f g e X s m) (z : Zone f g l) (d : Tail g (rm f) l)
    (hx : x < σ l) : ∃ w:I, w<σ l ∧ (σ l:ℝ)-w < 0.001*((σ l:ℝ)-x) ∧
      ∃ v:I, v<σ l ∧ ∀ i:I, v < i → i<σ l → Safe g w i := by
  have hh : q g < (σ l:ℝ) := z.less'.trans z.strict
  obtain ⟨w,hw,hw',hw''⟩ := regular_between
    (le_max_of_le_left (show 0≤q g from (lowerCut _).2.1))
    (max_lt hh (show (σ l:ℝ)-0.001*((σ l:ℝ)-x)<(σ l:ℝ) by
      linarith only [show (x:ℝ)<(σ l:ℝ) from hx])) (σ l).2.2 d.clean
  obtain ⟨hwq,hwe⟩ := max_lt_iff.mp hw
  obtain ⟨x₀,h₀,h₁,h₂⟩ := regular_between
    (add_nonneg (show 0≤q g from (lowerCut _).2.1) z.fr.rp)
    (show q g+rm f<q g+0.008 by linarith only [z.fr.small,z.fr.vp]) (z.deep.le.trans (σ l).2.2)
    (hw'' hwq hw')
  obtain ⟨v,hv,hv'⟩ := h₂ h₀ (h₁.trans z.deep)
  refine ⟨w,hw',by linarith only [hwe],v,hv,fun i hi hi' y hy k _ hk => ?_⟩
  exact Bool.le_iff_imp.mp (a.flat.alt (show x₀≤y from (h₁.trans hy).le) hk.le le_rfl) (hv' i hi hi')

namespace Hit
variable (c : Hit g l j) (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (z : Zone f g l) (d : Tail g (rm f) l) (hj : lowerCut g<j)
include c a b z d hj

theorem witness (hy : y<σ l) (hj' : j<w) (hw : w≤σ l) {P : Pair → Prop}
    (hp : ∀ᵐ v:Pair, P v) :
    ∃ i j₀:I, σ (lowerCut (flipOuter g)) < i ∧ y < i ∧ i<σ l ∧ j<j₀ ∧ j₀<w ∧
      P (i,j₀) ∧ Entry f g h l i j₀ ∧ D h i j₀<t g ∧
      ∀ x:I, q g+0.008<(x:ℝ) → g (x,i,j₀)=true := by
  obtain ⟨x,hx,hx',ha⟩ := c
  obtain ⟨u,hu,he,v,hv,hv'⟩ := near_end a z d hx'
  obtain ⟨i,hi,hi',he',hh⟩ := choose_rank
    (max_lt z.strict (max_lt hy hv)) ((ae_fwd ((b.entries a z).and hp)).and (b.covered a z))
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨hi₂,hi₃⟩ := max_lt_iff.mp hi₁
  obtain ⟨k,hk,hk',hk₀,hk₁⟩ := choose_rank hj' he'
  have e := hk₀ hi₀ hi' (hj.trans hk) (hk'.trans_le hw)
  have hc := hh (z.less'.trans hi₀) hi' u hu.le (hv' i hi₃ hi')
  exact ⟨i,k,hi₀,hi₂,hi',hk,hk',hk₁,e,e.promote z a.flat.alt
    (Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hk.le) (ha _ (z.less'.trans hi₀) hi')) hu.le hc he⟩

theorem safe (hw : j<w) (hw' : w ≤ σ l) : Safe g (σ l) w := by
  intro x hx y _ hy
  obtain ⟨i,k,_,hi,_,_,hk,_,_,_,he⟩ := c.witness a b z d hj hy hw hw'
    (Eventually.of_forall (fun _ => trivial))
  exact Bool.le_iff_imp.mp (a.flat.alt le_rfl hi.le hk.le) (he _ hx)

theorem boundary : σ (lowerCut (flipOuter g)) ≤ j := by
  by_contra! h'
  obtain ⟨i,k,hi,_,_,hk,hk',hh,he,hd,_⟩ :=
    c.witness a b z d hj z.strict h' z.strict.le (ae_after (b.earlier a))
  have hd' : 1-(k:ℝ) ≤ D h i k := by
    rw [← length]
    refine len_ae (show Ioi k ≤ᵐ[volume] outSet h i k from ?_)
    filter_upwards [hh,he.rows,volume.ae_ne (σ l)] with x hx hx' hn h₀
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hx' h).trans (c.safe a b z d hj (hk.trans h₀) h.le
        i (z.clean_high hi.le) k (hj.trans hk) (hk'.trans z.strict))
    exact hx (z.less'.trans hi) (hj.trans hk) h₀ h
  linarith only [hd,hd',show (k:ℝ)<1-t g from hk']

end Hit
#print axioms Hit.boundary

end Colouring.Continuum.Strip
