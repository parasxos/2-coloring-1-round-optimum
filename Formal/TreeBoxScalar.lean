module

public import TreeBoxBasic

@[expose] public section


namespace Colouring.Sharp.FirstData

open Colouring.Dyadic

variable {W Δ δ U K H C G X Y Z L V S F : Box}
variable {w D d A B T γ r u k h c x y z p q : ℝ}

theorem secant_holds (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    (ht : X.Holds (1-d)) (hg : G.Holds γ) (he : Y.Holds (A+B)) :
    (secant W Δ δ X G Y).Holds T := by
  have hx := Box.one_holds.div ten
  have hy := Box.one_holds.sub hx
  have hf := (Box.one_holds.div four).sub (hw.sub (Box.one_holds.div two)).sq
  have hc := sixtyFour.mul floorG_holds
  have h₀ := (((hx.sub (Box.one_holds.div three)).add (hc.mul hy.cube)).add
      ((hd.sub hx).mul (Box.one_holds.sub (hc.mul
         ((hy.sq.add (hy.mul ht)).add ht.sq))))).sub
      (hd.mul (((two.mul hf).sub (hD.sq.div two)).sub he))
  have hr := (sixtyFour.mul (hg.sub floorG_holds)).mul ht.cube
  have ht' : 0 ≤ 1-d := by linarith only [a.domain.2.2.2.2.2.1]
  have hγ : 0 ≤ γ-0.006019297417 := sub_nonneg.mpr a.gamma.1
  have hp : 0 ≤ 64*(γ-0.006019297417)*(1-d)^3 := by positivity
  exact (h₀.span (h₀.add hr) (z := T) (by linarith only [a.value, hp])
      (by linarith only [a.value])).raise Box.zero_holds a.nonneg.2.2.1

theorem direction_lower (a : BadContact w D d A B T γ r) :
    d*((1-2*w)*D-A+B) ≤ T := by
  have hd : 0 ≤ d := by linarith only [a.domain.2.2.2.2.1]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hd).trans a.direction

theorem direction_weak (a : BadContact w D d A B T γ r) :
    d*((1-2*w)*D-(A+B)) ≤ T := by
  have hd : 0 ≤ d := by linarith only [a.domain.2.2.2.2.1]
  exact (mul_le_mul_of_nonneg_left (by linarith only [a.nonneg.2.1]) hd).trans
    (direction_lower a)

theorem clipB_holds (a : BadContact w D d A B T γ r)
    (hu : U.Holds (1-2*w)) (hD : Δ.Holds D) (hd : δ.Holds d)
    (he : Y.Holds (A+B)) (hT : Z.Holds T) (hb : V.Holds B) :
    (clipB U Δ δ Y Z V).Holds B := by
  have hd' : 0 < d := by linarith only [a.domain.2.2.2.2.1]
  have hh := (le_div_iff₀ hd').mpr (by
    rw [mul_comm]
    exact direction_lower a : ((1-2*w)*D-A+B)*d ≤ T)
  exact (hb.cap he (le_add_of_nonneg_left a.nonneg.1)).cap
    (((he.add (hT.div hd)).sub (hu.mul hD)).div two) (by linarith only [hh])

theorem low_holds (hD : Δ.Holds (c-h)) (hk : K.Holds k)
    (hc : C.Holds c) (hh : H.Holds h) (hp : L.Holds p) (hq : V.Holds q)
    (hf : F.Holds (max p q/(h*k))) (he : Y.Holds (A+B)) (hb : Z.Holds B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (lowBox Δ K C H L V F Y Z).Holds (lowBound k c h p q A B) := by
  have ha := Box.zero_holds.span he hA (le_add_of_nonneg_right hB)
  have ab := (ha.mul hb).cap (he.sq.div four) prod_bound
  have J := hD.add (((Box.one_holds.top (hp.div hc)).mul he).div hk)
  have a := (hD.neg.add ((((two.add (hp.div hc)).top
    (Box.one_holds.add ((two.mul hq).div hh))).mul he).div hk)).top Box.zero_holds
  have h₀ := hf.sq.mul ab
  rw [← mul_assoc] at h₀
  exact hk.mul ((h₀.add (J.sq.div four)).add (a.sq.div twelve))

theorem min_holds (hD : Δ.Holds (c-h)) (hk : K.Holds k)
    (hc : C.Holds c) (hh : H.Holds h) (hp : L.Holds p) (hq : V.Holds q)
    (hf : F.Holds (max p q/(h*k))) (he : Y.Holds (A+B)) :
    (minBox Δ K C H L V F Y).Holds (minBound k c h p q A B) := by
  have J := hD.add (((Box.one_holds.top (hp.div hc)).mul he).div hk)
  have a := (hD.neg.add (((Box.one_holds.top (hq.div hh)).mul he).div hk)).top Box.zero_holds
  exact ((four.mul (J.add a)).add (two.mul (hf.mul he))).div three

theorem high_holds (hD : Δ.Holds (x-y)) (hk : K.Holds k)
    (hx : X.Holds x) (hy : S.Holds y) (hd : δ.Holds d)
    (hh : H.Holds (y-d)) (hp : L.Holds p) (hq : V.Holds q)
    (he : Y.Holds (A+B)) (hch : Z.Holds ((x-d)*(y-d))) :
    (highBox Δ K X S δ H L V Y Z).Holds (highBound k x y d p q A B) := by
  have h₀ := (hD.sq.div four).sub (hch.div two)
  have h₁ := (hk.sq.mul (hd.add (he.div (two.mul hh))).sq).div
      ((hk.add hy).mul (hk.add hx))
  exact (hk.mul (h₀.add h₁)).add ((hp.top hq).mul he)

end Colouring.Sharp.FirstData
