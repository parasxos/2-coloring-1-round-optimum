module

public import SharpLargeRows
public import TreeLargeActual

@[expose] public section


/-! A12–A13. Transfer the normalized support bounds back to the
one-sided faces in the actual optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f)))

def c₀ (f g : Rule) (l : I) := area f / height g l
def m₀ (f g : Rule) (l : I) := height g l-Strip.L g l/u g*c₀ f g l

structure Active (f g : Rule) (l : I) : Prop where
  room : edge g < σ l
  zero : rows g l = 0
  pos : 0 < β g l
  short : β g l < height g l
  cost : c₀ f g l < u g-gap g
  margin : 0 < m₀ f g l
  slack : area f < (u g-gap g+m₀ f g l)*m₀ f g l

include a b
theorem active (d : AtPrefix f l)
    (hs : bCut f*(u g*(q g-t g-bCut f)-area f) ≤ trace g l-baseline f g (σ l)) :
    Active f g l := by
  have hp := upos a.active.sel
  have hl : edge g < σ l := unitInterval.symm_lt_symm.mpr
    (show (l:ℝ)<t g from by rw [a.t_eq];exact (div_lt_div_iff_of_pos_right hp).mp d.short)
  have he : height g l=t f-l := by
    change 1-(l:ℝ)-(1-t g)=_
    rw [a.t_eq];ring
  have hd : gap g=q f-t f := by rw [gap,a.q_eq,a.t_eq]
  have h₀ : 0 < t f-(l:ℝ) := he ▸ (show 0 < height g l from sub_pos.mpr hl)
  have hg := d.gain_rows
  have hc := d.gain
  have hv := d.product
  have hr := d.ratio
  have hk := Scalar.guard_area d.toInputs
  unfold Scalar.S at hc hg
  obtain ⟨hg₁,hg₂⟩ := hg
  obtain ⟨hk₁,hk₂⟩ := hk
  field_simp at hc hg₁ hg₂ hv hr hk₁ hk₂
  have hx := no_rows a b hl (S:=bCut f*(u g*(q g-t g-bCut f)-area f))
    (by rw [hd,a.u_eq];linarith only [hr,hp])
    (by rw [hd,a.u_eq];linarith only [hk₁])
    (by rw [hd,a.u_eq];linarith only [hk₂])
    (by rw [hd,he];linarith only [hg₁])
    (by rw [hd,he,a.u_eq];linarith only [hv])
    (by rw [a.q_eq,a.t_eq,a.u_eq];linarith only [hc])
    (by rw [hd,he,a.q_eq,a.t_eq,a.u_eq];linarith only [hg₂]) hs
  have hm : Scalar.M (t f/u f-(l:ℝ)/u f) (area f/(u f)^2) = m₀ f g l/u f := by
    rw [Scalar.M,m₀,c₀,height_id,he,a.u_eq,← sub_div]
    field_simp
  obtain ⟨ht,hu⟩ := d.bounds
  have hf := d.full_room
  rw [hm] at hu hf
  rw [← sub_div] at ht
  field_simp at ht hu hf
  refine ⟨hl,hx.1,hx.2.1,hx.2.2,?_,by linarith only [hu,hp],?_⟩
  · rw [c₀,he,hd,a.u_eq,div_lt_iff₀ h₀]
    linarith only [ht,mul_lt_mul_of_pos_right hr h₀,mul_pos hp h₀]
  rw [hd,a.u_eq]
  linarith only [hf]

#print axioms active
end Colouring.Continuum.Large
