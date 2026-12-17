module

public import SharpEulerCost
public import SharpCubicReady

@[expose] public section


/-! R11 and R12. In the complementary range of stopping prefixes,
the raw Euler price strictly misses its required value. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large

variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}

set_option maxHeartbeats 600000 in
theorem price_test (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
    (c : Frame f g h l p n) (hr:height g l ≤ 0.068*u g ∨ 0.096*u g ≤ Large.gap g) :
    let U := u g
    let z := Large.gap g
    let H := height g l
    let α := Large.α g l
    let β := Large.β g l
    ∃ S:ℝ, Euler.Region (z/U) (H/U) S ∧ S*z^2 ≤ bCut f*(z-bCut f) ∧ H+z ≤ α ∧ 2*z ≤ β ∧
       (3.90-1/U)*(z/U)*(1+z/U)/16 ≤4*(Cubic.Q (1/U) (z/U) (bCut f/U)-Cubic.Q₀) ∧
       ∀ E M:ℝ, 0≤E → 0≤M → (α-H)*β*M + Euler.rawD U z H α β S*E ≤ Euler.rawW U z H α β S →
         Euler.rawCost U z H α β E M < Euler.rawδ U z H β := by
  intro U z H α β
  have v := cubic_inputs a b c
  have hu : 0<U := upos a.term.sel
  have hm : H/U*(H/U+z/U)+bCut f/U*(z/U-bCut f/U) ≤
      (α/U-H/U)*(β/U-H/U-z/U)*(1-α/U-β/U) := by
    have hc : U*bCut f*(z-bCut f) ≤ shell f g l := c.floor
    have hb : shell f g l+U*H*(H+z) ≤ (α-H)*(β-H-z)*(U-α-β) := c.bound
    field_simp
    linarith only [hc,hb]
  obtain ⟨hl,hh,hq,S,hS,hp⟩ := v.ready (α:=α/U) (β:=β/U)
    (div_lt_div_of_pos_right c.left hu)
    (by rw [←add_div]; exact div_lt_div_of_pos_right c.right hu)
    (by rw [←add_div,div_lt_iff₀ hu,one_mul];exact c.total)
    (by rw [←add_div,div_le_div_iff_of_pos_right hu,le_div_iff₀ hu];exact c.longer) hm
    (by rw [div_le_iff₀ hu,le_div_iff₀ hu];exact hr)
  have he : H+z ≤ α := (div_le_div_iff_of_pos_right hu).mp (by rw [add_div];exact hl)
  have hd : 2*z ≤ β := (div_le_div_iff_of_pos_right hu).mp (by rw [mul_div_assoc];exact hh)
  have hb : S*z^2 ≤ bCut f*(z-bCut f) := by
    change S*(z/U)^2 ≤ bCut f/U*(z/U-bCut f/U) at hp
    field_simp at hp
    linarith only [hp]
  have ac : Euler.Actual U z H α β S := by
    refine ⟨hu,hS,?_,?_,?_,?_,?_,?_⟩
    · rw [div_le_div_iff_of_pos_right hu]
      linarith only [he]
    · exact div_pos (by linarith only [show H+z<β from c.right]) hu
    · rw [Euler.raw_b hu]
      exact hh
    · field_simp
      linarith only [show α+β<U from c.total]
    · unfold Euler.W Euler.C
      rw [sub_div α H,sub_div (β-H) z,sub_div β H]
      linarith only [hm,hp]
    unfold Euler.C
    linarith only [hp,v.cube]
  exact ⟨S,hS,hb,he,hd,hq,fun _ _ h₁ h₂ hw => ac.cost h₁ h₂ hw⟩

#print axioms price_test
end Colouring.Continuum.Residual
