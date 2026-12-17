module

public import SharpDyadicMul
public import SharpBad

@[expose] public section


/-! Dyadic evaluation of the two trials and a single absorption.
All constants, including the division by four in the gap, use
outward rounding. -/

namespace Colouring.Sharp.Cover
open Dyadic

def gap (d h q B c s D : Box) : Box :=
  d*h-q*B/d-c*s-((s-D).top 0).sq/4

def loss (l η : Box) : Box := l.sq/(4*(l-η))

def gain (t j L E K ε d D γ τ q X : Box) : Box :=
  let l := L+j*E/K
  let η := (ε-j*d*D/K).top 0
  let C₂ := 192*γ*τ.sq+2*d-1-q*K+X
  let C₃ := (256*γ*τ-(1-q)-τ/3).top 0
  let C₄ := 1/3+128*γ
  t-loss l η/j-j*(C₂+C₃*(j*E)+C₄*(j*E).sq)

def theta (K d D C Cp R E h B c U : Box) : Box :=
  let z := U/d
  let m := (E.bot ((h*E+D*B)/c)).bot (R*U)
  (2*d*D+z)/(4*K*d)+R*(Cp*(d*D+z)/2+K*(Cp.sq/3+C.sq/4)*m)

def bound (K d θ : Box) : Box := d.sq/(4*K*(1-θ))

def price (w D τ d q t c h X γ : Box) : Box :=
  let α := D/2
  let u := 1-2*w
  let v := 2*(1/4-(w-1/2).sq)-D.sq/2
  τ*d+c*h-(v-X-q*t)/2+12*γ*τ.sq+(τ/3-u/2+4*γ*τ)*α+(1/6+γ/2)*α.sq

def margin (w D τ d q t c h X γ R Z Λ : Box) : Box :=
  let L₂ := Λ*(R*Z*D).sq
  let N₁ := 25*L₂+48*γ*τ.sq/25
  t*h*(1/2-(1/d+R)*Z)-L₂-(price w D τ d q t c h X γ+N₁)/4

open Dyadic.Box

lemma h2 : (2:Box).Holds 2 := by simpa using ofNat_holds 2
lemma h3 : (3:Box).Holds 3 := by simpa using ofNat_holds 3
lemma h4 : (4:Box).Holds 4 := by simpa using ofNat_holds 4
lemma h6 : (6:Box).Holds 6 := by simpa using ofNat_holds 6
lemma h12 : (12:Box).Holds 12 := by simpa using ofNat_holds 12
lemma h25 : (25:Box).Holds 25 := by simpa using ofNat_holds 25
lemma h48 : (48:Box).Holds 48 := by simpa using ofNat_holds 48
lemma h128 : (128:Box).Holds 128 := by simpa using ofNat_holds 128
lemma h192 : (192:Box).Holds 192 := by simpa using ofNat_holds 192
lemma h256 : (256:Box).Holds 256 := by simpa using ofNat_holds 256

variable {w D τ d q t c h X γ R Z Λ E K j L ε s B C Cp U : Box}
  {w' D' τ' d' q' t' c' h' X' γ' R' Z' Λ' E' K' j' L' ε' s' B' C' Cp' U' : ℝ}

theorem gap_sound (hd : d.Holds d') (hh : h.Holds h') (hq : q.Holds q') (hb : B.Holds B')
    (hc : c.Holds c') (hs : s.Holds s') (hD : D.Holds D') :
    (gap d h q B c s D).Holds (d'*h'-q'*B'/d'-c'*s'-(max (s'-D') 0)^2/4) :=
  (((hd.mul hh).sub ((hq.mul hb).div hd)).sub (hc.mul hs)).sub
    (((hs.sub hD).top zero_holds).sq.div h4)

theorem loss_sound (hl : L.Holds L') (he : ε.Holds ε') : (loss L ε).Holds (lossFactor L' ε') :=
  hl.sq.div (h4.mul (hl.sub he))

theorem gain_sound (ht : t.Holds t') (hj : j.Holds j') (hL : L.Holds L')
    (he : E.Holds E') (hk : K.Holds K') (hε : ε.Holds ε') (hd : d.Holds d')
    (hD : D.Holds D') (hg : γ.Holds γ') (ht' : τ.Holds τ') (hq : q.Holds q') (hx : X.Holds X') :
    (gain t j L E K ε d D γ τ q X).Holds
      (gainRate t' j' (L'+j'*E'/K') (max (ε'-j'*d'*D'/K') 0)
        (192*γ'*τ'^2+2*d'-1-q'*K'+X') (256*γ'*τ'-(1-q')-τ'/3)
        (1/3+128*γ') E') := by
  have hl := hL.add ((hj.mul he).div hk)
  have hn := (hε.sub (((hj.mul hd).mul hD).div hk)).top zero_holds
  have hC₂ := (((((h192.mul hg).mul ht'.sq).add (h2.mul hd)).sub one_holds).sub (hq.mul hk)).add hx
  have hC₃ := ((((h256.mul hg).mul ht').sub (one_holds.sub hq)).sub (ht'.div h3)).top zero_holds
  have hC₄ := (one_holds.div h3).add (h128.mul hg)
  exact (ht.sub ((loss_sound hl hn).div hj)).sub (hj.mul
    ((hC₂.add (hC₃.mul (hj.mul he))).add (hC₄.mul (hj.mul he).sq)))

theorem theta_sound (hk : K.Holds K') (hd : d.Holds d') (hD : D.Holds D')
    (hC : C.Holds C') (hp : Cp.Holds Cp') (hr : R.Holds R') (he : E.Holds E')
    (hh : h.Holds h') (hb : B.Holds B') (hc : c.Holds c') (hu : U.Holds U') :
    (theta K d D C Cp R E h B c U).Holds
      (absorption K' d' D' C' Cp' R' (U'/d')
        (min (min E' ((h'*E'+D'*B')/c')) (R'*U'))) := by
  have hz := hu.div hd
  have hm := (he.bot (((hh.mul he).add (hD.mul hb)).div hc)).bot (hr.mul hu)
  exact ((((h2.mul hd).mul hD).add hz).div ((h4.mul hk).mul hd)).add
    (hr.mul (((hp.mul ((hd.mul hD).add hz)).div h2).add
      ((hk.mul ((hp.sq.div h3).add (hC.sq.div h4))).mul hm)))

theorem bound_sound (hk : K.Holds K') (hd : d.Holds d') (hu : U.Holds U') :
    (bound K d U).Holds (absorbed K' d' U') :=
  hd.sq.div ((h4.mul hk).mul (one_holds.sub hu))

theorem price_sound (hw : w.Holds w') (hD : D.Holds D') (hτ : τ.Holds τ')
    (hd : d.Holds d') (hq : q.Holds (w'+D'/2)) (ht : t.Holds (w'-D'/2))
    (hc : c.Holds c') (hh : h.Holds h') (hx : X.Holds X') (hg : γ.Holds γ') :
    (price w D τ d q t c h X γ).Holds (resetPrice τ' d' (w'+D'/2) (w'-D'/2) c' h' X' γ') := by
  have ha := hD.div h2
  have hu := one_holds.sub (h2.mul hw)
  have hv := (h2.mul ((one_holds.div h4).sub (hw.sub (one_holds.div h2)).sq)).sub (hD.sq.div h2)
  have hb := (((hτ.mul hd).add (hc.mul hh)).sub (((hv.sub hx).sub (hq.mul ht)).div h2)).add
    ((h12.mul hg).mul hτ.sq)
  have he := hb.add ((((hτ.div h3).sub (hu.div h2)).add ((h4.mul hg).mul hτ)).mul ha)
  have hs := he.add (((one_holds.div h6).add (hg.div h2)).mul ha.sq)
  refine Eq.mp (congrArg (fun z => Box.Holds _ z) ?_) hs
  unfold resetPrice
  ring

theorem margin_sound (hw : w.Holds w') (hD : D.Holds D') (hτ : τ.Holds τ')
    (hd : d.Holds d') (hq : q.Holds (w'+D'/2)) (ht : t.Holds (w'-D'/2))
    (hc : c.Holds c') (hh : h.Holds h') (hx : X.Holds X') (hg : γ.Holds γ')
    (hr : R.Holds R') (hz : Z.Holds Z') (hl : Λ.Holds Λ') :
    (margin w D τ d q t c h X γ R Z Λ).Holds
      (resetMargin τ' d' (w'+D'/2) (w'-D'/2) c' h' X' γ' R' Z' Λ') := by
  have hp := price_sound hw hD hτ hd hq ht hc hh hx hg
  have hv := hl.mul ((hr.mul hz).mul hD).sq
  have hn := (h25.mul hv).add (((h48.mul hg).mul hτ.sq).div h25)
  have hm := (ht.mul hh).mul ((one_holds.div h2).sub (((one_holds.div hd).add hr).mul hz))
  have hs := (hm.sub hv).sub ((hp.add hn).div h4)
  refine Eq.mp (congrArg (fun z => Box.Holds _ z) ?_) hs
  unfold resetMargin
  rw [show w'+D'/2-(w'-D'/2) = D' by ring]

#print axioms margin_sound
end Colouring.Sharp.Cover
