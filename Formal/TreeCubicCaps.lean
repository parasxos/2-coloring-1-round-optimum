module

public import SharpCubicData

@[expose] public section


/-! R12. Two intervals suffice for the displacement estimate. The
positive branch of the binary comparison handles the remaining range. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h α β : ℝ} {n : ℕ}

private lemma arm (hh : 0.068 ≤ h) (hz : 0.096 ≤ z) (hz' : z ≤ 0.125)
    (ha : h+z ≤ α) (hb : h+z < β) (ht : α+β < 1)
    (hm : h*(h+z) ≤ (α-h)*(β-h-z)*(1-α-β)) : 2*z ≤ β := by
  by_contra! hβ
  have hw : (α-h)*(1-α-β) ≤ 0.15 := by
    have hu : 0 ≤ 1-h-β := by linarith only [ha,hz,ht]
    have hv : 1-h-β ≤ 0.768 := by linarith only [hh,hz,hb]
    linarith only [sq_nonneg ((α-h)-(1-α-β)),pow_le_pow_left₀ hu hv 2]
  have hw' : 0 ≤ β-h-z := by linarith only [hb]
  have hl := mul_le_mul hh (add_le_add hh hz) (by norm_num) (by linarith only [hh])
  linarith only [hl,hm,mul_le_mul_of_nonneg_right hw hw',hβ,hh,hz']

namespace Inputs
variable (a:Inputs N z e κ h n)
include a

lemma long_caps (hh : 0.068 ≤ h) (hz : 0.096 ≤ z) :
    z ≤ 0.125 ∧ h ≤ 0.081 ∧ e ≤ 21/26*z ∧ 105/676*z^2 ≤ e*(z-e) := by
  have hs := a.charge a.cap (show (6:ℝ)/49 ≤ 6/7*(1-6/7) by norm_num)
  have hc : z ≤ 0.125 := ((a.shell (u:=0.068) (v:=0.125) hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).resolve_left hh.not_gt).le
  have hd : h ≤ 0.081 := ((a.shell (u:=0.081) (v:=0.096) hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).resolve_right hz.not_gt).le
  have hn : 6 ≤ n := a.count a.cap (by norm_num; linarith only [hc,hd,a.lo])
  have he : e ≤ 21/26*z := by
    have hv := a.e_cap hn
    norm_num at hv
    linarith only [hv]
  exact ⟨hc,hd,he,a.charge he (by norm_num)⟩

lemma displacement (hz : z ≤ 0.125) (he : e ≤ 21/26*z) :
    (3.90-N)*z*(1+z)/16 ≤ 4*(Q N z e-Q₀) := by
  rcases le_total 3.90 N with hn|hn
  · have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (mul_nonneg a.zp.le (add_nonneg zero_le_one a.zp.le))
    linarith only [hh,a.floor]
  have hs := pow_le_pow_left₀ (show 0 ≤ e-z/2 by linarith only [a.e_floor,a.zp])
    (show e-z/2 ≤ 1/26 by linarith only [he,hz]) 2
  have ht := mul_le_mul hn hs (sq_nonneg _) (by norm_num)
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul hz (add_le_add_right hz 1)
    (add_nonneg zero_le_one a.zp.le) (by norm_num)) (sub_nonneg.mpr hn)
  unfold Q Q₀
  rcases le_total N 3.8 with h|h
  · have hu : (N-3)^2 ≤ 0.8^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ N-2.2 by linarith only [a.lo])]
    linarith only [mul_le_mul h hu (sq_nonneg _) (by norm_num),ht,hw,a.lo]
  have hu := pow_le_pow_left₀ (show 0 ≤ N-3 by linarith only [h])
    (show N-3 ≤ 0.9 by linarith only [hn]) 2
  linarith only [mul_le_mul hn hu (sq_nonneg _) (by norm_num),ht,hw,h]

theorem euler_caps (hh : 0.068 ≤ h) (hz : 0.096 ≤ z)
    (ha : h+z ≤ α) (hb : h+z < β) (ht : α+β < 1)
    (hm : h*(h+z)+e*(z-e) ≤ (α-h)*(β-h-z)*(1-α-β)) :
    z ≤ 0.125 ∧ h ≤ 0.081 ∧ 105/676*z^2 ≤ e*(z-e) ∧ 2*z ≤ β ∧
    (3.90-N)*z*(1+z)/16 ≤ 4*(Q N z e-Q₀) := by
  obtain ⟨hz',hh',he,hs⟩ := a.long_caps hh hz
  have hn := mul_nonneg a.ep.le (show 0 ≤ z-e by linarith only [he,a.zp])
  exact ⟨hz',hh',hs,arm hh hz hz' ha hb ht ((le_add_of_nonneg_right hn).trans hm),
    a.displacement hz' he⟩

#print axioms euler_caps
end Inputs
end Colouring.Continuum.Residual.Cubic
