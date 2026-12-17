module

public import SharpSupportBeats

@[expose] public section


/-! W02. The real Euler bound and both normalizations of the
column cost lie in their corresponding dyadic enclosures. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
variable {Z H I J T U : Box} {z h i j t r : ℝ}

lemma ratio {n d:ℕ} {x:ℝ} (h : x=(n:ℝ)/d) :
    (Box.point n/Box.point d).Holds x :=
  h.symm ▸ ((Box.nat_holds n).div (Box.nat_holds d))

lemma δ_holds (hz : Z.Holds z) (hh : H.Holds h) (hj : J.Holds j) :
    (δBox Z H J).Holds (δ z h j) := by
  have hQ : Euler.qBox.Holds Cubic.Q₀ := by
    convert ((Box.ofNat_holds 8).mul (Box.ofNat_holds 6019297417)).div
      (Box.ofNat_holds 1000000000000) using 1
    · rfl
    norm_num [Cubic.Q₀]
  have hw := Box.ofNat_holds
  exact (((((((hw 4).mul hQ).sub (Box.one_holds.div (hw 6))).add
    (hh.cube.div (hw 12))).sub (hh.div (hw 4))).add
    (hz.mul ((((hh.sq.div (hw 4)).sub (hh.div (hw 8))).add
      ((hw 245).div (hw 1000))).sub ((hw 5).div (hw 16))))).add
    (hz.sq.mul (((((hw 3).mul hh).div (hw 16)).add ((hw 245).div (hw 1000))).sub
      ((hw 23).div (hw 64))))).add (((hw 29).mul hz.cube).div (hw 192)) |>.add
    ((hh.add hz).mul (hj.sub ((Box.one_holds.sub hh).div (hw 2))).sq)

lemma r_holds (hz : Z.Holds z) (hh : H.Holds h) (hj : J.Holds j) :
    (rBox Z H J).Holds (R z h j) := by
  have hb := (hj.add hh).add hz
  have hv := (Box.one_holds.sub hz).sub hj
  have hc := hh.add hz
  have hw := Box.ofNat_holds
  have ha := ((((hc.mul hv).sub (hh.mul hb)).top
    (hc.mul ((hv.add (hc.top ((hw 2).mul hz))).sub hb))).top Box.zero_holds).div hb
  have hf := ((hj.sq.add (hc.mul (((hw 2).mul hz).sub hh))).top Box.zero_holds).div hb
  exact ha.top ((hf.mul hz).div (((hw 2).mul hh).add hz))

lemma next_holds (hz : Z.Holds z) (hh : H.Holds h) (hj : J.Holds j) :
    (rNext Z H J).Holds (nextR z h j) :=
  ((((hz.mul ((Box.one_holds.sub hz).sub hj)).div (hj.add hz)).sub hh).top Box.zero_holds)

lemma two_holds : (2:Box).Holds 2 := by simpa using Box.ofNat_holds 2
lemma four_holds : (4:Box).Holds 4 := by simpa using Box.ofNat_holds 4

end Colouring.Continuum.Residual.Support
