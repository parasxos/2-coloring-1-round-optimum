module

public import SharpSpikeCheck

@[expose] public section


/-! Interpretation of the real expressions in the A05 checker. -/

namespace Colouring.Sharp.SpikeCheck
open Colouring.Dyadic Box

theorem two : (2:Box).Holds 2 := ofNat_holds 2
theorem three : (3:Box).Holds 3 := ofNat_holds 3
theorem four : (4:Box).Holds 4 := ofNat_holds 4
theorem third : ((1:Box)/3).Holds (1/3) := one_holds.div three

theorem vlo : ((37230:Box)/100000).Holds 0.37230 := by
  convert (ofNat_holds 37230).div (ofNat_holds 100000) using 1
  norm_num
theorem vhi : ((37269:Box)/100000).Holds 0.37269 := by
  convert (ofNat_holds 37269).div (ofNat_holds 100000) using 1
  norm_num
theorem ulo : ((254:Box)/1000).Holds 0.254 := by
  convert (ofNat_holds 254).div (ofNat_holds 1000) using 1
  norm_num
theorem uhi : ((256:Box)/1000).Holds 0.256 := by
  convert (ofNat_holds 256).div (ofNat_holds 1000) using 1
  norm_num
theorem coeff : ((68:Box)/1000).Holds 0.068 := by
  convert (ofNat_holds 68).div (ofNat_holds 1000) using 1
  norm_num
theorem gap : ((3:Box)/1000).Holds 0.003 := by
  convert (ofNat_holds 3).div (ofNat_holds 1000) using 1
  norm_num
theorem gapHi : ((2:Box)/100).Holds 0.02 := by
  convert (ofNat_holds 2).div (ofNat_holds 100) using 1
  norm_num
theorem vmax : ((8:Box)/1000).Holds 0.008 := by
  convert (ofNat_holds 8).div (ofNat_holds 1000) using 1
  norm_num
theorem qmax : ((38:Box)/100).Holds 0.38 := by
  convert (ofNat_holds 38).div (ofNat_holds 100) using 1
  norm_num
theorem forty : ((4:Box)/10).Holds 0.4 := by
  convert (ofNat_holds 4).div (ofNat_holds 10) using 1
  norm_num

variable {T G J U Q Δ B H Y A R V : Box} {t g j u q D b h y a r v : ℝ}

theorem curv_sound (ht : T.Holds t) : (curv T).Holds (spikeCurv t) := by
  have hk := one_holds.sub (two.mul ht)
  exact two.mul (((one_holds.div four).sub ((hk.add (two.mul uhi)).div four)).add
    (coeff.mul ((hk.sq.add ((two.mul hk).mul ulo)).add (three.mul ulo.sq))))

theorem F_sound (ht : T.Holds t) (hv : rank.Holds v) : (F T).Holds (spikeF t v) := by
  have x := ht.sub third
  have y := hv.sub third
  convert ((two.mul ((y.sq.add (y.mul x)).add x.sq)).add y).add x using 1
  · rfl
  unfold spikeF
  ring

theorem den_sound (ht : T.Holds t) (hb : B.Holds b) (hu : U.Holds u) (hd : Δ.Holds D)
    (hr : R.Holds r) : (den T B U Δ R).Holds (spikeDen t b u D r) :=
  ht.sq.sub ((((((ht.add hb).mul hu).sub ((ht.sub hb).mul (forty.mul ht))).top
    zero_holds).add ((ht.add hb).mul hd)).mul hr)

theorem cost_sound (ht : T.Holds t) (hq : Q.Holds q) (hu : U.Holds u) (hd : Δ.Holds D)
    (hg : G.Holds g) (hj : J.Holds j) (hh : H.Holds h) (ha : A.Holds a) (hy : Y.Holds y) :
    (cost T Q U Δ G J H A Y).Holds (spikeCost t q u D g j h a y) := by
  have hm := (hg.mul (one_holds.sub hg)).cap (one_holds.div four)
    (by linarith only [sq_nonneg (g-1/2)])
  have hk := one_holds.sub (two.mul ht)
  have hc : (128:Box).Holds 128 := ofNat_holds 128
  exact ((((((one_holds.add (hq.div hu)).add (hd.div ht)).mul ha).mul hy).add
    ((((((hj.mul hq.sq).div hu).add ((hq.mul hd).div ht)).mul hg).mul hh).mul hy)).add
    ((((hq.sq.div two).add (hk.sq.div hc)).add hd.sq).mul (hg.mul hh).sq)).add
    (((hm.mul hh.sq).mul hq).mul ht)

end Colouring.Sharp.SpikeCheck
