module

public import SharpMatchActive
public import StrictMatchingScale

@[expose] public section


/-! K10. Bounds valid on a complete interval of the inverse
central length. All seven intervals in the lower range use the
same proof of the root and area estimates. -/
noncomputable section
namespace Colouring.Matching.Slim
open Colouring.Continuum Residual.Arms.Step
variable {p d H r y ρ lo hi T c a v b : ℝ}

structure Region (p d H r y ρ:ℝ) : Prop where
  pl : 1.6 ≤ p
  dl : 0 ≤ d
  du : d ≤ 0.30
  hl : 0.104 ≤ H
  hu : H ≤ 0.127
  up : H*p ≤ 1/2
  rl : 0 ≤ r
  ru : r ≤ 0.011*p^2
  yl : 0 ≤ y
  xu : ρ ≤ 0.3222
  active : W p d H ≤ (1+d)^2/4+limit d+limit d^2/2

def floorW (p d:ℝ) := W p d 0.104
def cost (p d H r y ρ:ℝ) :=
  F p ρ+r*(W p d H-limit d-limit d^2/2)-B d+
    (0.932*p-1-d+6*limit d+quad p d H y)*d^2/32-limit d*Large.GH d

namespace Region
variable (s:Region p d H r y ρ)
include s
lemma quad_floor (h:lo≤p) (hl:0≤lo) (ha:a≤0.646*lo^2+2)
    (hv:v≤8*0.104*lo*(1-0.104*lo)) (hc:0<a+v) (hb:(a+v)*b≤a*v) :
    b≤quad p d H y := by
  have hp:=hl.trans h
  have h₁:a≤A p H:=by
    unfold A
    linarith only [ha,pow_le_pow_left₀ hl h 2,
      mul_le_mul_of_nonneg_right s.hu (sq_nonneg p)]
  have he:0.104*lo≤H*p:=mul_le_mul s.hl h hl (by linarith only [s.hl])
  have h₂:v≤V p H+4*d*y:=by
    unfold V
    linarith only [hv,mul_nonneg (sub_nonneg.mpr he) (show 0≤1-H*p-0.104*lo by
      linarith only [he,s.up]),mul_nonneg s.dl s.yl]
  have hw:b≤a*y^2+v*(1-y)^2:=by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hb,sq_nonneg ((a+v)*y-v)]
  unfold quad
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg y))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))

lemma area_floor (h:lo≤p) (hl:1.6≤lo) (hd:d≤hi) (hu:hi≤0.30) :
    floorW lo hi ≤ W p d H := by
  have hp:0≤lo:=by linarith only [hl]
  have ht:0≤T₀ lo hi:=by unfold T₀;linarith only [hl,hu]
  have hs:T₀ lo hi≤T₀ p d:=by unfold T₀;linarith only [h,hd]
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hs 2) (by norm_num))
    (mul_le_mul (mul_le_mul s.hl h hp (by linarith only [s.hl])) hs ht
      (mul_nonneg (by linarith only [s.hl]) (hp.trans h)))

lemma upper_limit : 0≤limit d ∧ limit d≤0.30 := by
  exact ⟨s.dl.trans (le_max_left ..),max_le s.du (by linarith only [s.du])⟩

lemma high_area (hp:2.65≤p) : 0≤r*(W p d H-limit d-limit d^2/2) := by
  have h:=s.area_floor hp (by norm_num) s.du le_rfl
  have h₀:0.36≤W p d H:=le_trans (by norm_num [floorW,W,T₀]) h
  exact mul_nonneg s.rl (by linarith only [h₀,s.upper_limit.2,
                              pow_le_pow_left₀ s.upper_limit.1 s.upper_limit.2 2])

lemma root_floor (h:lo≤p) (hl:1.6≤lo) (hx:c≤(lo^2-1)*(3-0.6444/lo-1/lo^2)/48) :
    c*(1-ρ*p)^2≤F p ρ := by
  have hp:0<lo:=by linarith only [hl]
  have h₀:0<p:=hp.trans_le h
  have h₁ : 2*ρ/p≤0.6444/lo := div_le_div₀ (by norm_num)
    (by linarith only [s.xu]) hp h
  have h₂:1/p^2≤1/lo^2:=one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le h 2)
  have he:0≤3-0.6444/lo-1/lo^2:=by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hp.le,hl]
  have hw:=mul_le_mul (show lo^2-1≤p^2-1 by linarith only [pow_le_pow_left₀ hp.le h 2])
    (show 3-0.6444/lo-1/lo^2≤3-2*ρ/p-1/p^2 by linarith only [h₁,h₂]) he
    (show 0≤p^2-1 by linarith only [pow_le_pow_left₀ (by norm_num) s.pl 2])
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (1-ρ*p)),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (1-ρ*p))]

def credit (x y:ℝ):=(1-1/x^2)*(y*(1-0.323*y))^2*(3-0.646/x-1/x^2)/48
def penalty (x y:ℝ):=0.011*y^2*max (0.345-floorW x 0.30) 0

lemma interval_root (h:lo≤p) (u:p≤hi) (hl:1.6≤lo) (hu:hi≤2.65) :
    credit lo hi ≤ F p ρ := by
  have hp:0<lo:=by linarith only [hl]
  have hp':0<p:=hp.trans_le h
  have hk:0≤hi:=hp'.le.trans u
  have h₃:0≤3-0.646/lo-1/lo^2:=by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hp.le,hl]
  have h₁ : 2*ρ/p≤0.646/lo := div_le_div₀ (by norm_num)
    (by linarith only [s.xu]) hp h
  have h₂:1/p^2≤1/lo^2:=one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le h 2)
  have he:0≤1-1/lo^2:=by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  have hh:hi*(1-0.323*hi)≤p*(1-ρ*p):=by
    linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0≤0.323*(p+hi)-1 by
      linarith only [s.pl,u]),mul_le_mul_of_nonneg_right s.xu (sq_nonneg p),sq_nonneg p]
  have hw:=mul_le_mul (show 1-1/lo^2≤1-1/p^2 by linarith only [h₂])
    (pow_le_pow_left₀ (mul_nonneg hk (by linarith only [hu])) hh 2)
    (sq_nonneg _) (by linarith only [he,h₂])
  have h₄:=mul_le_mul hw (show 3-0.646/lo-1/lo^2≤3-2*ρ/p-1/p^2 by
    linarith only [h₁,h₂]) h₃ (mul_nonneg (by linarith only [he,h₂]) (sq_nonneg _))
  have eq:(1-1/p^2)*(p*(1-ρ*p))^2=(p^2-1)*(1-ρ*p)^2:=by field_simp
  rw [eq] at h₄
  exact div_le_div_of_nonneg_right h₄ (by norm_num)

lemma support_box (h:lo≤p) (u:p≤hi) (hl:1.6≤lo) (hu:hi≤2.65)
    (hb:0.0053≤credit lo hi-penalty lo hi) :
    0.0053≤F p ρ+r*(W p d H-limit d-limit d^2/2) := by
  have hp:0≤p:=by linarith only [s.pl]
  have hr:=s.ru.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp u 2) (by norm_num))
  have he:=s.area_floor h hl s.du le_rfl
  have ha:=s.upper_limit
  have ht:limit d+limit d^2/2-W p d H ≤ max (0.345-floorW lo 0.30) 0 :=
    le_trans (by linarith only [ha.2,pow_le_pow_left₀ ha.1 ha.2 2,he]) (le_max_left ..)
  have hv:=mul_le_mul_of_nonneg_left ht s.rl
  unfold penalty at hb
  linarith only [hb,s.interval_root h u hl hu,hv,mul_le_mul_of_nonneg_right hr
    (le_max_right (0.345-floorW lo 0.30) 0)]

set_option maxHeartbeats 850000 in
lemma support_low (h:p≤2.65) :
    0.0053≤F p ρ+r*(W p d H-limit d-limit d^2/2) := by
  have h₀:=s.pl
  rcases le_total p 1.77 with hu|h₁
  · exact support_box s h₀ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  rcases le_total p 1.96 with hu|h₂
  · exact support_box s h₁ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  rcases le_total p 2.12 with hu|h₃
  · exact support_box s h₂ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  rcases le_total p 2.26 with hu|h₄
  · exact support_box s h₃ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  rcases le_total p 2.38 with hu|h₅
  · exact support_box s h₄ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  rcases le_total p 2.51 with hu|h₆
  · exact support_box s h₅ hu (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])
  exact support_box s h₆ h (by norm_num) (by norm_num) (by norm_num [credit,penalty,floorW,W,T₀,max_def])

#print axioms support_low
#print axioms root_floor
#print axioms quad_floor
end Region
end Colouring.Matching.Slim
