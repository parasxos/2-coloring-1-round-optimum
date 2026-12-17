module

public import SharpCap

@[expose] public section


/-! C08 of alt-deletion.md at 72d0ca1. Instead of bounding second
derivatives of the rational functions, clear x² and use polynomial
bounds on the shifted variable in each of the three support rows. -/

namespace Colouring.Sharp
noncomputable section

def support (x b m : ℝ) :=
  x^2*b*(b-1+2*x+2*m*x^2)+(1-m^2*x^2*b)*(0.001858-2*x^3/3)

private theorem row_one {x : ℝ} (hx : 0.096 < x) (hx' : x ≤ 1/8) :
    0 < support x (0.518-0.482*x) 10.2 := by
  let y := x-0.105
  have hl : -0.025 ≤ y := by unfold y; linarith
  have hu : y ≤ 0.025 := by unfold y; linarith
  have hs : 0 ≤ 0.025^2-y^2 := by nlinarith
  rw [show x = y+0.105 by unfold y; ring]
  unfold support
  linarith only [sq_nonneg (y+0.0002),sq_nonneg y,sq_nonneg (y^2),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (y^2)),
    mul_nonneg hs (sq_nonneg (y^2))]

private theorem row_two {x : ℝ} (hx : 0.096 < x) (hx' : x ≤ 1/8) :
    0 < support x (0.242-0.758*x) 17.4 := by
  let y := x-0.117
  have hl : -0.025 ≤ y := by unfold y; linarith
  have hu : y ≤ 0.025 := by unfold y; linarith
  have hs : 0 ≤ 0.025^2-y^2 := by nlinarith
  rw [show x = y+0.117 by unfold y; ring]
  unfold support
  linarith only [sq_nonneg (y+0.0003),sq_nonneg y,mul_nonneg hs (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (y^2)),
    mul_nonneg hs (sq_nonneg (y^2))]

private theorem row_three {x : ℝ} (hx : 0.096 < x) (hx' : x ≤ 0.10921) :
    0 < support x (0.262-0.738*x) 12 := by
  let y := x-0.10921
  have hl : -0.025 ≤ y := by unfold y; linarith
  have hu : y ≤ 0 := by unfold y; linarith
  have hs : 0 ≤ 0.025^2-y^2 := by nlinarith
  rw [show x = y+0.10921 by unfold y; ring]
  unfold support
  linarith only [hu,sq_nonneg y,mul_nonneg hs (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (y^2)),
    mul_nonneg hs (sq_nonneg (y^2))]

private theorem x_lower {x z p : ℝ} (hx : 0 < x)
    (hp : x ≤ p*(1-2*p)) (hz : z ≤ p^2) (hd : 0.001858 < x^2*(z+2*x/3)) :
    0.096 < x := by
  have he : x+13/20*z ≤ 5/27 := by
    linarith only [hp,hz,sq_nonneg (p-10/27)]
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_left he (sq_nonneg x)
  linarith only [hd,h1,h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.096^2-x^2 by nlinarith),
    mul_nonneg (sub_nonneg.mpr h) hx.le]

private theorem support_test {x C H b m : ℝ} (hx : 0 < x) (hc : 0 < C) (hh : 0 < H)
    (hm : x^2 ≤ C*H*(1-C-H-2*x)) (hd : 0.001858 < x^2*(C*H+2*x/3))
    (hl : H ≤ b) (hu : b ≤ C) (hg : 0 < 1-m^2*x^2*b) :
    support x b m < 0 := by
  have hb := hh.trans_le hl
  have h1 : b*(C+H) ≥ b^2 + C*H := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have h2 : C*H*(1-C-H-2*x) ≥ C*H*(2*m*x^2-m^2*x^2*C*H) := by
    linarith only [hm,mul_nonneg (sq_nonneg x) (sq_nonneg (1-m*C*H))]
  have h3 := le_of_mul_le_mul_left h2 (mul_pos hc hh)
  unfold support
  linarith only [mul_lt_mul_of_pos_left hd hg,
    mul_le_mul_of_nonneg_left h3 (mul_pos (pow_pos hx 2) hb).le,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

private theorem factor_positive {m x b M X : ℝ} (hx : 0 < x)
    (hx' : x ≤ X) (hb : b ≤ M) (hM : 0 < M) (hm : m^2*X^2*M < 1) :
    0 < 1-m^2*x^2*b := by
  apply sub_pos.mpr
  refine lt_of_le_of_lt ?_ hm
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ m^2*x^2)).trans (by gcongr)

private theorem normalized_deletion {x C H : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1/8) (hh : 0 < H) (ho : H ≤ C)
    (hm : x^2 ≤ C*H*(1-C-H-2*x)) (hd : 0.001858 < x^2*(C*H+2*x/3)) :
    0.096 < x ∧ 0.242-0.758*x < H ∧ C < 0.518-0.482*x ∧
    (C+H)/2 + x < 0.426*(1+x) ∧ (x ≤ 0.10921 → 0.262-0.738*x < H) := by
  have hc := hh.trans_le ho
  have hu : 0 < 1-C-H-2*x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hh).le h,(pow_pos hx 2)]
  let p := (C+H)/2
  have hp : 0 < p := by unfold p; positivity
  have hz : C*H ≤ p^2 := by unfold p; nlinarith [sq_nonneg (C-H)]
  have he : x ≤ p*(1-2*p) := by
    apply le_of_mul_le_mul_right _ (show 0 < p+x by positivity)
    have h := mul_le_mul_of_nonneg_right hz hu.le
    unfold p at *
    linarith only [hm,h]
  have hx0 := x_lower hx he hz hd
  have hp' : p < 0.371 := by by_contra! h; nlinarith
  have hw : (C+H)/2 + x < 0.426*(1+x) := by
    change p+x < _
    linarith only [he,hp',sq_nonneg (p-0.371)]
  refine ⟨hx0,?_,?_,hw,?_⟩
  · by_contra! hl
    have hu' : 0.242-0.758*x ≤ C := by
      by_contra! h
      have hh' : C*H+2*x/3 ≤ 0.174^2+2*(1/8)/3 := by nlinarith
      have hh'' := mul_le_mul (pow_le_pow_left₀ hx.le hx' 2) hh' (by positivity) (by positivity)
      linarith
    have hg := factor_positive hx hx' (show 0.242-0.758*x ≤ 0.174 by linarith)
      (by norm_num) (m := 17.4) (by norm_num)
    exact (row_two hx0 hx').not_ge (support_test hx hc hh hm hd hl hu' hg).le
  · by_contra! hu'
    have hh' : H ≤ 0.518-0.482*x := by unfold p at hp'; linarith
    have hg := factor_positive hx hx' (show 0.518-0.482*x ≤ 0.518 by linarith)
      (by norm_num) (m := 10.2) (by norm_num)
    exact (row_one hx0 hx').not_ge (support_test hx hc hh hm hd hh' hu' hg).le
  · intro hm'
    by_contra! hl
    have hu' : 0.262-0.738*x ≤ C := by
      by_contra! h
      have hh' : C*H+2*x/3 ≤ 0.196^2+2*0.10921/3 := by nlinarith
      have hh'' := mul_le_mul (pow_le_pow_left₀ hx.le hm' 2) hh' (by positivity) (by positivity)
      linarith
    have hg := factor_positive hx hx' (show 0.262-0.738*x ≤ 0.196 by linarith)
      (by norm_num) (m := 12) (by norm_num)
    exact (row_three hx0 hm').not_ge (support_test hx hc hh hm hd hl hu' hg).le

/-- C08 including the conditional small-price bound. -/
theorem deletion_bounds {q t d A B J γ : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/9) (ho : t ≤ q)
    (hbal : BottomBalance d q t A B J) (hg : Colouring.Tree.gammaT ≤ γ)
    (hdelete : γ ≤ 5/864+d^2/(8*(1-d)^4)*((q-d)*(t-d)+2*(1-d)*d/3)) :
    12/137 < d ∧ 0.242 < t ∧ q < 0.518 ∧ (q+t)/2 < 0.426 ∧
    (d ≤ 0.09845 → 0.262 < t) := by
  obtain ⟨hq,ht,hA,_,_,hJ,he⟩ := hbal
  have ht' : 0 < 1-d := by linarith
  let C := (q-d)/(1-d)
  let H := (t-d)/(1-d)
  let x := d/(1-d)
  have hc : 0 < q-d := by linarith
  have hh : 0 < t-d := by linarith
  have hm : x^2 ≤ C*H*(1-C-H-2*x) := by
    unfold x C H
    field_simp
    linarith only [hJ,he,mul_nonneg hh.le hA]
  have h0 : 0.001858 < x^2*(C*H+2*x/3) := by
    have h1 : γ ≤ 5/864 + x^2*(C*H+2*x/3)/8 := by
      refine hdelete.trans_eq ?_
      unfold x C H
      field_simp
    linarith only [h1,hg,gamma_bounds.1]
  obtain ⟨h1,h2,h3,h4,h5⟩ := normalized_deletion (x := x) (C := C) (H := H) (by unfold x; positivity)
    (by unfold x; field_simp; linarith) (by unfold H; positivity)
    (div_le_div_of_nonneg_right (sub_le_sub ho (le_refl d)) ht'.le) hm h0
  unfold C H x at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp at h1
    linarith
  · field_simp at h2
    linarith
  · field_simp at h3
    linarith
  · field_simp at h4
    linarith
  · intro h
    specialize h5 (by field_simp; linarith)
    field_simp at h5
    linarith

end
end Colouring.Sharp
