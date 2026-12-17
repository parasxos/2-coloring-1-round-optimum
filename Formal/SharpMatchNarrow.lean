module

public import SharpMatchLow

@[expose] public section


/-! K10. Reduce the upper shell cost to polynomials, with the
enlarged small-gap cubic kept through its full range. -/
noncomputable section
namespace Colouring.Matching.Slim
open Colouring.Continuum Residual.Arms.Step
variable {p d H r y ρ lo hi T c a v b : ℝ}

namespace Region
variable (s:Region p d H r y ρ)
include s


omit s in
lemma short_limit (h:d≤5/24) : limit d=0.125+0.4*d := by
  unfold limit;rw [max_eq_right (by linarith only [h])];ring

omit s in
lemma long_limit (h:5/24≤d) : limit d=d := by
  unfold limit;rw [max_eq_left (by linarith only [h])]

lemma short_price (h:d≤5/24) : limit d*Large.GH d ≤ 0.00475-0.014*d^2 := by
  have hp:=s.upper_limit.1
  have hd:=s.dl
  have he: d^2/4≤0.0197 := by linarith only [pow_le_pow_left₀ hd h 2]
  rw [Large.GH,Large.G,max_eq_left he,mul_max_of_nonneg _ _ hp,short_limit h]
  apply max_le
  · linarith only [h,pow_le_pow_left₀ hd h 2]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d),sq_nonneg (d-0.06),
    sq_nonneg d,hd,show 0≤d^4 by positivity]

lemma long_price (h:5/24≤d) : Large.GH d=Large.G d := by
  have hm:1-d≤19/24:=by linarith only [h]
  exact max_eq_left (le_trans (by linarith only [pow_le_pow_left₀ (show 0≤1-d by linarith only [s.du]) hm 3] : (1-d)^3/27≤0.0197) (le_max_left ..))

lemma price_all : limit d*Large.GH d ≤ 0.00485+0.022*d^2 := by
  rcases le_total d (5/24) with hd|hd
  · linarith only [s.short_price hd,sq_nonneg d]
  rw [s.long_price hd,long_limit hd,Large.G,mul_max_of_nonneg _ _ s.dl]
  refine max_le ?_ ?_
  · linarith only [sq_nonneg (d-0.45),s.dl]
  linarith only [mul_le_mul_of_nonneg_right s.du (sq_nonneg d),pow_le_pow_left₀ s.dl s.du 2]

lemma base_lower :
    B d ≤ -0.00205+0.0178*d+0.0266*d^2-0.0226*d^3 := by
  unfold B κ₀ Q₀
  linarith only [s.dl,sq_nonneg d,pow_nonneg s.dl 3,
    mul_le_mul_of_nonneg_right s.du (pow_nonneg s.dl 3)]

lemma simple {X Y:ℝ} (hb:X≤F p ρ+r*(W p d H-limit d-limit d^2/2))
    (ha:a≤0.932*p+quad p d H y) (hy:limit d*Large.GH d ≤ Y) :
    X+0.00205-0.0178*d+((a-1+6*limit d)/32-0.0266)*d^2-0.0087*d^3-Y ≤ cost p d H r y ρ := by
  unfold cost
  linarith only [hb,s.base_lower,mul_le_mul_of_nonneg_right ha (sq_nonneg d),hy,pow_nonneg s.dl 3]

lemma positive_low (h:p≤2.65) : 0<cost p d H r y ρ := by
  have hv : 0.84≤quad p d H y:=s.quad_floor (a:=3.65) (v:=1.109) s.pl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he:=s.simple (s.support_low h)
    (show 0.932*1.6+0.84≤0.932*p+quad p d H y by linarith only [s.pl,hv]) s.price_all
  have hl : 0.125+0.4*d≤limit d:=le_trans (by linarith) (le_max_right ..)
  apply lt_of_lt_of_le _ he
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg d),
    mul_nonneg (sq_nonneg (d-0.226)) (show 0≤d+0.452 by linarith only [s.dl]),
    sq_nonneg (d-0.22),sq_nonneg (d-0.24),s.dl]

lemma bound_short (hd:d≤5/24) : p≤2.343+2.55*d := by
  by_contra! h
  have ht:1.6≤2.343+2.55*d:=by linarith only [s.dl]
  have hw:=(s.area_floor h.le ht le_rfl (by linarith only [s.du])).trans s.active
  rw [short_limit hd] at hw
  unfold floorW W T₀ at hw
  linarith only [hw,sq_nonneg (d-0.18),sq_nonneg (d-0.175)]

lemma bound_long (hd:5/24≤d) : p≤2.132+3.57*d := by
  by_contra! h
  have ht:1.6≤2.132+3.57*d:=by linarith only [s.dl]
  have hw:=(s.area_floor h.le ht le_rfl (by linarith only [s.du])).trans s.active
  rw [long_limit hd] at hw
  unfold floorW W T₀ at hw
  linarith only [hw,sq_nonneg (d-0.25),sq_nonneg (d-0.255)]

#print axioms positive_low
#print axioms bound_short
#print axioms bound_long
end Region
end Colouring.Matching.Slim
