module

public import SharpSupportPrice

@[expose] public section


/-! W02. Both charges are paid out of the same error budget. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support

variable {u z h α β E M:ℝ}

def rate (u z h β:ℝ) := u*R (z/u) (h/u) ((β-h-z)/u)

lemma rates (hp:0<u) (hh:0<h) (hz:0<z) (hb:0<β) :
    0 ≤ rate u z h β ∧
    max 0 ((h+z)*(u+h-β)-Euler.rawEll z h β*β) ≤ rate u z h β*β ∧
    z*max 0 (β-2*(h+z)+3*z*(h+z)/β) ≤ rate u z h β*(2*h+z) := by
  let c := h/u+z/u
  let j := (β-h-z)/u
  let v := 1-z/u-j
  let r := R (z/u) (h/u) j
  have he : b (z/u) (h/u) j=β/u := Euler.raw_b hp
  have hc : c=(h+z)/u := (add_div ..).symm
  have hv : v=(u+h-β)/u := by unfold v j;field_simp;ring
  have ht : max c (2*(z/u))=max (h+z) (2*z)/u := by
    rw [hc,←mul_div_assoc]
    exact ((show Monotone (fun x:ℝ => x/u) from fun _ _ h => div_le_div_of_nonneg_right h hp.le).map_max ..).symm
  have hl : max (max (c*v-h/u*(β/u)) (c*(v+max c (2*(z/u))-β/u))) 0 / (β/u) ≤ r := by
    rw [←he]; exact le_max_left ..
  have hd : max (j^2+c*(2*(z/u)-h/u)) 0 / (β/u) * (z/u) / (2*(h/u)+z/u) ≤ r := by
    rw [←he];exact le_max_right ..
  have hr : 0 ≤ r := (div_nonneg (le_max_right ..) (by positivity)).trans hl
  have hu : 0 ≤ rate u z h β := mul_nonneg hp.le hr
  refine ⟨hu,max_le (mul_nonneg hu hb.le) ?_,?_⟩
  · rw [ht,hc,hv,div_le_iff₀ (by positivity)] at hl
    have hu := (max_le_iff.mp (max_le_iff.mp hl).1)
    change _ ≤ u*r*β
    unfold Euler.rawEll
    rcases min_choice h ((h+z)*(1-max (h+z) (2*z)/β)) with h₁|h₁
    · have h₂ := hu.1
      rw [h₁]
      field_simp at h₂
      linarith only [h₂]
    have h₂ := hu.2
    rw [h₁]
    field_simp at h₂ ⊢
    linarith only [h₂,mul_le_mul_of_nonneg_right h₂ hb.le]
  rcases max_choice 0 (β-2*(h+z)+3*z*(h+z)/β) with h₁|h₁
  · rw [h₁,mul_zero]
    exact mul_nonneg hu (by positivity)
  have he := (div_le_div_of_nonneg_right
    (le_max_left (j^2+c*(2*(z/u)-h/u)) 0) (show 0≤β/u by positivity))
  have hs := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (show 0≤z/u by positivity))
    (show 0≤2*(h/u)+z/u by positivity)).trans hd
  rw [h₁]
  change _ ≤ u*r*(2*h+z)
  rw [hc] at hs
  unfold j at hs
  field_simp at hs ⊢
  linarith only [hs]

lemma pay (hp:0<u) (hh:0<h) (hz:0<z) (hb:h+z<β) (hi:h<α)
    (he:0≤E) (hm:0≤M)
    (hd:2*h+z ≤ Euler.rawD u z h α β 0.16)
    (hw:(α-h)*β*M+Euler.rawD u z h α β 0.16*E ≤ Euler.rawW u z h α β 0.16) :
    Euler.rawCost u z h α β E M ≤
      u^3*(R (z/u) (h/u) ((β-h-z)/u)*A (z/u) (h/u) ((α-h)/u) ((β-h-z)/u)) := by
  have hi := sub_pos.mpr hi
  obtain ⟨hr,hh',hz'⟩ := rates hp hh hz ((add_pos hh hz).trans hb)
  apply le_of_mul_le_mul_right _ hi
  calc
    Euler.rawCost u z h α β E M*(α-h) =
        max 0 ((h+z)*(u+h-β)-Euler.rawEll z h β*β)*((α-h)*M)+
        z*max 0 (β-2*(h+z)+3*z*(h+z)/β)*E := by
      unfold Euler.rawCost
      field_simp
    _ ≤ rate u z h β*β*((α-h)*M)+rate u z h β*(2*h+z)*E :=
      add_le_add (mul_le_mul_of_nonneg_right hh' (mul_nonneg hi.le hm))
        (mul_le_mul_of_nonneg_right hz' he)
    _ ≤ rate u z h β*Euler.rawW u z h α β 0.16 := by
      have hh := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd he)).trans hw
      linarith only [mul_le_mul_of_nonneg_left hh hr]
    _ = _ := by
      rw [Euler.raw_width hp,A,rate]
      field_simp

#print axioms pay
end Colouring.Continuum.Residual.Support
