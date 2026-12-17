module

public import SharpSupportChord
public import SharpSupportNewPrice
public import StrictSupportReady
public import TreeChildFinal

@[expose] public section


/-! W04. Convert the second tests to the original units of the parent,
after the first reflected perturbation. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support
variable {u z h α β:ℝ}

theorem extend (hu:0<u) (hh:0<h) (hi:h<α) (hj:h+z<β)
    (a:Valid (z/u) (h/u) ((α-h)/u) ((β-h-z)/u))
    (d:Last (z/u) (h/u) ((α-h)/u) ((β-h-z)/u)) :
    Extension u z h α β := by
  have hp := sub_pos.mpr hi
  have hq : 0<β-h-z := by linarith only [hj]
  have hw : 0 < α-h-z := by
    have hc := a.long a.signs.1
    rw [div_lt_div_iff_of_pos_right hu] at hc
    exact sub_pos.mpr hc
  have he : (α-h)/u*G (z/u) (h/u) ((α-h)/u) ((β-h-z)/u) =
      Euler.rawW u z h α β 0.16/(β-h-z)/u^2 := by
    rw [G_scale hu]
    field_simp
  have h₀ := a.range d
  have h₁ := a.first_margin d
  have h₂ := a.second_margin d a.signs.1
  have h₃ := d.Amax
  have h₄ := a.ib.trans_lt d.Bmax
  have hb := And.intro d.bmin d.bmax
  rw [A_scale hu] at h₃
  rw [he] at h₁ h₂ h₄
  rw [show b (z/u) (h/u) ((β-h-z)/u) = β/u from Euler.raw_b hu] at hb
  refine ⟨(div_lt_iff₀ hu).mp d.small,(lt_div_iff₀ hu).mp d.large,?_,?_,
    (lt_div_iff₀ hu).mp hb.1,(div_lt_iff₀ hu).mp (by norm_num at hb ⊢; exact hb.2),?_,?_,
    (div_lt_iff₀ (pow_pos hu 2)).mp h₃,(div_lt_iff₀ (pow_pos hu 2)).mp h₄⟩
  · have hc := h₀.1
    field_simp at hc
    linarith only [hc]
  · have hc := h₀.2
    field_simp at hc
    linarith only [hc]
  · field_simp at h₁ ⊢
    linarith only [h₁]
  rw [←sub_div] at h₂
  field_simp at h₂ ⊢
  linarith only [h₂]

#print axioms extend
end Colouring.Continuum.Residual.Support

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


include a b c
theorem extension (hm:Bottom g l) (hf:Fixed g l) : Arms.Wide g l :=
  Support.extend (upos a.term.sel) c.pos c.left c.right (valid a b c) (last_test a b c hm hf)

theorem wide : Arms.Wide g l :=
  extension a b c (bottom a b c)
    ((levels a b c (first_phase a b c)).mono fun _ hx hy => (hx hy).1)

#print axioms wide
end Colouring.Continuum.Residual.Mark
