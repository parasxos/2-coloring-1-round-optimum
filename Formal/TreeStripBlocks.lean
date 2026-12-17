module

public import StripPrefix

@[expose] public section


/-! A09. Adding one strip to a finite partition. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

def Blocks.push (p : Blocks) (l β : I) : Blocks where
  lo i := if σ l < i then p.lo i else σ β
  hi i := if σ l < i then p.hi i else σ l

theorem Uniform.push {b : ℝ} (h : Uniform p l b) (hw : l < β) (he : (β:ℝ)-l=b) :
    Uniform (p.push l β) β b := by
  have hv : σ β < σ l := unitInterval.symm_lt_symm.mpr hw
  refine ⟨?_,?_,σ l,?_,?_⟩
  · filter_upwards [h.interior,volume.ae_ne (σ l)] with i hi hn hx
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp only [Blocks.push,ite_eq_right hl.not_gt]
      refine ⟨le_rfl,hx,hl,?_⟩
      change 1-(l:ℝ)-(1-(β:ℝ)) = b
      linarith only [he]
    simp only [Blocks.push,ite_eq_left hl]
    exact ⟨hv.le.trans (hi hl).1,(hi hl).2⟩
  · filter_upwards [h.interior,h.same,volume.ae_ne (σ l)] with i hi hs hn _
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp only [Blocks.push,ite_eq_right hl.not_gt]
      filter_upwards with j _ hj
      exact ⟨ite_eq_right hj.not_gt,ite_eq_right hj.not_gt⟩
    simp only [Blocks.push,ite_eq_left hl]
    filter_upwards [hs hl] with j hj h₁ h₂
    simpa only [ite_eq_left ((hi hl).1.trans_lt h₁)] using hj h₁ h₂
  · change 1-(l:ℝ) = 1-(β:ℝ)+b
    linarith only [he]
  filter_upwards with i _ hi
  exact ⟨ite_eq_right hi.not_gt,ite_eq_right hi.not_gt⟩

#print axioms Uniform.push
end Colouring.Continuum.Strip
