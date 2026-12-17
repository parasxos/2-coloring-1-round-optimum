module

public import SharpRate
public import SharpDirection

@[expose] public section


/-! The absorption inequality in alt-delta §4. The iteration can
be repeated with any new upper bound on the same correction. -/

noncomputable section
namespace Colouring.Sharp

def absorption (K d D C C' R z w : ℝ) :=
  (2*d*D+z)/(4*K*d) + R*(C'*(d*D+z)/2 + K*(C'^2/3+C^2/4)*w)

def absorbed (K d θ : ℝ) := d^2/(4*K*(1-θ))

variable {T R r ζ K d D z w C C' : ℝ}

private theorem first_absorption (hk : 0 < K) (hd : 0 < d) (hD : 0 ≤ D)
    (hz : |ζ| ≤ z) (ht : d*|ζ| ≤ T) :
    (d*D+ζ)^2/(4*K) ≤ d^2*D^2/(4*K)+(2*d*D+z)/(4*K*d)*T := by
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*d*D+z by
    have := (abs_nonneg ζ).trans hz
    positivity)
  have hb := mul_le_mul_of_nonneg_left hz (abs_nonneg ζ)
  have hc := mul_le_mul_of_nonneg_left (le_abs_self ζ) (mul_nonneg hd.le hD)
  have he : (d*D+ζ)^2 ≤ d^2*D^2+(2*d*D+z)*|ζ| := by
    linarith only [hb,hc,sq_abs ζ]
  field_simp
  linarith only [ha,mul_le_mul_of_nonneg_left he hd.le]

private theorem raw_absorption (hk : 0 < K) (hd : 0 < d) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hc : 0 ≤ C')
    (hz : |ζ| ≤ z) (hw : r ≤ w) (ht : d*|ζ| ≤ T) (hR : r ≤ R*T)
    (he : T/K ≤ ((d*D+ζ)/K)^2/4+|(d*D+ζ)/K| *C'*r/2+(C'^2/3+C^2/4)*r^2) :
    T ≤ d^2*D^2/(4*K)+absorption K d D C C' R z w*T := by
  rw [abs_div,abs_of_pos hk] at he
  have h₀ : T ≤ (d*D+ζ)^2/(4*K)+|d*D+ζ| *C'*r/2+K*(C'^2/3+C^2/4)*r^2 := by
    apply (div_le_div_iff_of_pos_right hk).mp
    refine he.trans_eq ?_
    field_simp
  have h₁ := first_absorption hk hd hD hz ht
  have h₂ : |d*D+ζ| ≤ d*D+z :=
    (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (mul_nonneg hd.le hD)).le hz)
  have h₃ := mul_le_mul h₂ hR hr ((abs_nonneg _).trans h₂)
  have h₄ := mul_le_mul hw hR hr (hr.trans hw)
  unfold absorption
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₃ hc,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ K*(C'^2/3+C^2/4) by positivity)]

theorem absorption_step (hk : 0 < K) (hd : 0 < d) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hc : 0 ≤ C')
    (hz : |ζ| ≤ z) (hw : r ≤ w) (ht : d*|ζ| ≤ T) (hR : r ≤ R*T)
    (he : T/K ≤ ((d*D+ζ)/K)^2/4+|(d*D+ζ)/K| *C'*r/2+(C'^2/3+C^2/4)*r^2)
    (hθ : absorption K d D C C' R z w < 1) :
    T ≤ absorbed K d (absorption K d D C C' R z w)*D^2 := by
  have h := raw_absorption hk hd hD hr hc hz hw ht hR he
  let θ := absorption K d D C C' R z w
  have h₁ : T*(1-θ) ≤ d^2*D^2/(4*K) := by unfold θ; linarith only [h]
  refine ((le_div_iff₀ (sub_pos.mpr hθ)).mpr h₁).trans_eq ?_
  unfold absorbed
  have hθ' := sub_pos.mpr hθ
  field_simp

#print axioms absorption_step
end Colouring.Sharp
