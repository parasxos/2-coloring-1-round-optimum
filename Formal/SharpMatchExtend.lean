module

public import SharpMatchIntro

@[expose] public section


/-! K04. Pick an exact finite strip count. The smaller-parent
branch is impossible using the stronger K01 localization. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

open Colouring.Matching

lemma equal_strips {K D x:ℝ} (hk:0<K) (hd:0<D) (hx:0<x) :
    ∃ n:ℕ, ∃ d:ℝ, 0<n ∧ 0<d ∧ d≤D ∧ n*d=x ∧
      8*x*K*D^2-32*x*K*d*(D/2-d/3) ≤ (4*K/3)*max (2*x) D*D^2 := by
  let n:=⌈x/D⌉₊
  have hn : 0<n:=Nat.ceil_pos.mpr (div_pos hx hd)
  have he:0<(n:ℝ):=by exact_mod_cast hn
  have h₁:= (div_le_iff₀ hd).mp (Nat.le_ceil (x/D))
  have h₂:= (lt_div_iff₀ hd).mp (Nat.ceil_lt_add_one (div_nonneg hx.le hd.le) |>
    fun h=>show (n:ℝ)-1<x/D from sub_lt_iff_lt_add.mpr h)
  let d:=x/n
  have hu : d≤D := (div_le_iff₀ he).mpr (by rw [mul_comm];exact h₁)
  have hl : 0<d:=div_pos hx he
  have hm : (n:ℝ)*d=x:=mul_div_cancel₀ _ he.ne'
  refine ⟨n,d,hn,hl,hu,hm,?_⟩
  rcases le_total D (2*d) with h|h
  · have hh:D^2/6≤d*(D/2-d/3) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hx hk).le,
      mul_le_mul_of_nonneg_right (le_max_left (2*x) D) (show 0≤K*D^2 by positivity)]
  have heq:n=1 := by
    by_contra hn'
    have h₃ : 2≤(n:ℝ) := by exact_mod_cast (show 2≤n by omega)
    linarith only [h₂,hm,mul_le_mul_of_nonneg_left h he.le,
      mul_le_mul_of_nonneg_right h₃ hd.le]
  have hw : d=x:=by simpa only [heq,Nat.cast_one,one_mul] using hm
  rw [←hw,max_eq_right h]
  linarith only [mul_nonneg hk.le (pow_nonneg (sub_nonneg.mpr h) 3)]

include a b c
theorem matching_positive : 0< matchX g l := by
  have hw:=parameters a b c
  have he : 0.29< matchK g l := hw.kmin
  unfold matchX
  linarith only [mul_lt_mul_of_pos_right he (show 0<1/u g by linarith only [hw.Nlo]),hw.Nlo,hw.zp]

theorem have_extension (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hx:JointFlat (residual g l)) :
    let K:=matchK g l
    let D:=matchD g l
    let x:=matchX g l
    ∃ n:ℕ, ∃ d:ℝ, 0<n ∧ 0<d ∧ d≤D ∧ n*d=x ∧
      8*x*K*D^2-32*x*K*d*(D/2-d/3) ≤ (4*K/3)*max (K*(1/u g)-(1-z g)) D*D^2 := by
  dsimp only
  have he:=parameters a b c
  have hd:1.8*z g< matchD g l:=(match_inputs a b c hp hr hx).2.1
  have hk:0.29< matchK g l:=he.kmin
  have hw:=equal_strips (show 0< matchK g l by linarith only [hk])
    (show 0< matchD g l by linarith only [hd,he.zp]) (matching_positive a b c)
  rw [show 2*matchX g l=matchK g l*(1/u g)-(1-z g) by unfold matchX;ring] at hw
  exact hw

#print axioms have_extension
end Colouring.Continuum.Residual.Arms.Swap
