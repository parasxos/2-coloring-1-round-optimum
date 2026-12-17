module

public import TreeBox

@[expose] public section


namespace Colouring.Sharp

open Colouring.Dyadic

structure FirstSound (a : FirstData) (w D d A B T γ : ℝ) : Prop where
  reject : a.reject = false
  q : a.q.Holds (w+D/2)
  t : a.t.Holds (w-D/2)
  u : a.u.Holds (1-2*w)
  K : a.K.Holds (1-2*w+d)
  τ : a.τ.Holds (1-d)
  c : a.c.Holds (w+D/2-d)
  h : a.h.Holds (w-D/2-d)
  γ : a.γ.Holds γ
  E : a.E.Holds (A+B)
  C :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let h := t-d
    let c := q-d
    a.C.Holds (max (t+B/h) (q+A/c)/(h*K))
  Cp :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let h := t-d
    let c := q-d
    let P := t+B/h
    let Q := q+A/c
    a.Cp.Holds ((max P Q+minBound K c h P Q A B)/(h*K))
  ready :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let h := t-d
    let c := q-d
    let P := t+B/h
    let Q := q+A/c
    a.ready = true → highBound K q t d P Q A B < 0 ∧
      minBound K c h P Q A B + Q*B/(h*K) ≤ h
  B : a.B.Holds B
  T : a.T.Holds T

namespace FirstData

variable {W Δ δ U K H C G X Y Z L V : Box}
variable {w D d A B T γ r u k h c x y z : ℝ}

theorem two : (2:Box).Holds 2 := Box.ofNat_holds 2
theorem three : (3:Box).Holds 3 := Box.ofNat_holds 3
theorem four : (4:Box).Holds 4 := Box.ofNat_holds 4
theorem eight : (8:Box).Holds 8 := Box.ofNat_holds 8
theorem ten : (10:Box).Holds 10 := Box.ofNat_holds 10
theorem twelve : (12:Box).Holds 12 := Box.ofNat_holds 12
theorem sixtyFour : (64:Box).Holds 64 := Box.ofNat_holds 64

theorem floorG_holds : floorG.Holds 0.006019297417 := by
  unfold floorG
  convert (Box.ofNat_holds 6019297417).div (Box.ofNat_holds 1000000000000) using 1
  norm_num

theorem q_max : ((518:Box)/1000).Holds 0.518 := by
  convert (Box.ofNat_holds 518).div (Box.ofNat_holds 1000) using 1
  norm_num

theorem t_min : ((242:Box)/1000).Holds 0.242 := by
  convert (Box.ofNat_holds 242).div (Box.ofNat_holds 1000) using 1
  norm_num

theorem ch_holds (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    (hc : C.Holds (w+D/2-d)) (hh : H.Holds (w-D/2-d)) :
    (chBox W Δ δ C H).Holds ((w+D/2-d)*(w-D/2-d)) := by
  exact (hc.mul hh).cap ((hw.sub hd).sq.sub (hD.sq.div four)) (by linarith)

theorem gamma_holds (a : BadContact w D d A B T γ r)
    (hd : δ.Holds d) (ht : X.Holds (1-d))
    (hch : Y.Holds ((w+D/2-d)*(w-D/2-d))) :
    (gammaCap δ X Y).Holds γ := by
  have hk : ((2554:Box)/10000).Holds 0.2554 := by
    convert (Box.ofNat_holds 2554).div (Box.ofNat_holds 10000) using 1
    norm_num
  have hk' : ((1:Box)-2554/10000).Holds 0.7446 := by
    convert Box.one_holds.sub hk using 1
    norm_num
  have hg := (Box.one_holds.add (three.mul ((hk.mul hk'.sq).div four))).div
      (Box.ofNat_holds 192)
  have he := (hd.sq.mul (hch.add (((two.mul ht).mul hd).div three))).div
      (eight.mul ht.sq.sq)
  exact (floorG_holds.span ((Box.ofNat_holds 310405).div (Box.ofNat_holds 50937984))
    a.gamma.1 a.gamma.2.1).cap (hg.add he) (by
      norm_num
      convert a.gamma.2.2 using 1
      norm_num
      ring)

theorem m_holds (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    (hu : U.Holds (1-2*w)) (ht : X.Holds (1-d))
    (hch : Y.Holds ((w+D/2-d)*(w-D/2-d))) :
    (mBox W Δ δ U X Y).Holds ((1-2*w-d)*(w+D/2-d)*(w-D/2-d)-d^2*(1-d)) := by
  have he := ((hu.sub hd).mul hch).sub (hd.sq.mul ht)
  rw [← mul_assoc] at he
  have hf := (hw.mul (((Box.one_holds.div (Box.ofNat_holds 9)).sub hd).mul
      (two.sub (three.mul hw)) |>.sub (two.mul (hw.sub (Box.one_holds.div three)).sq))).sub
        (((hu.sub hd).mul hD.sq).div four)
  exact (he.cap hf (by norm_num; linarith)).raise Box.zero_holds a.bottom.1

theorem prod_bound : A*B ≤ (A+B)^2/4 := by nlinarith [sq_nonneg (A-B)]

theorem tighten_holds (hm : X.Holds x) (hk : K.Holds k) (hh : H.Holds h)
    (he : Y.Holds (A+B)) (hk' : 0 < k) (hh' : 0 < h)
    (hcap : A+B ≤ (x+A*B/k)/h) : (tighten X K H Y).Holds (A+B) := by
  refine he.cap ((hm.add (he.sq.div (four.mul hk))).div hh) (hcap.trans ?_)
  apply div_le_div_of_nonneg_right _ hh'.le
  apply add_le_add_right
  convert div_le_div_of_nonneg_right (prod_bound (A := A) (B := B)) hk'.le using 1
  ring

theorem initialE_holds (hm : X.Holds x) (hk : K.Holds k) (hc : C.Holds c)
    (hh : H.Holds h) (hk' : 0 < k) (hh' : 0 < h)
    (hl : x/c ≤ A+B) (hu : A+B ≤ 2*x/h) (hcap : A+B ≤ (x+A*B/k)/h) :
    (initialE X K C H).Holds (A+B) := by
  have e := (hm.div hc).span ((two.mul hm).div hh) hl hu
  have p := tighten_holds hm hk hh e hk' hh' hcap
  have q := tighten_holds hm hk hh p hk' hh' hcap
  have t := tighten_holds hm hk hh q hk' hh' hcap
  exact tighten_holds hm hk hh t hk' hh' hcap

end FirstData
end Colouring.Sharp
