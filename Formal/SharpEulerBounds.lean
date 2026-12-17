module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Enclosure lemmas for the Euler test, and the
necessary area and product inequalities on every feasible point. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic

structure Feasible (z h s i j : ℝ) : Prop where
  region : Region z h s
  ilower : z ≤ i
  jpos : 0<j
  right : 2*z≤b z h j
  total : i+j<1-2*h-z
  nonneg : 0≤W z h s i j
  cube : 27*C z h s ≤ (1-2*h-z)^3

variable {Z H S J : Box} {z h s i j:ℝ}

lemma δBox_holds (hz : Z.Holds z) (hh : H.Holds h) (hj : J.Holds j) :
    (δBox Z H J).Holds (δ z h j) := by
  have hQ : qBox.Holds Cubic.Q₀ := by
    convert ((Box.ofNat_holds 8).mul (Box.ofNat_holds 6019297417)).div
      (Box.ofNat_holds 1000000000000) using 1
    · rfl
    norm_num [Cubic.Q₀]
  have hw := Box.ofNat_holds
  exact (((((((hw 4).mul hQ).sub (Box.one_holds.div (hw 6))).add
    (hh.cube.div (hw 12))).sub (hh.div (hw 4))).add
    (hz.mul ((((hh.sq.div (hw 4)).sub (hh.div (hw 8))).add
      ((hw 39).div (hw 160))).sub ((hw 5).div (hw 16))))).add
    (hz.sq.mul (((((hw 3).mul hh).div (hw 16)).add ((hw 39).div (hw 160))).sub
      ((hw 1441).div (hw 4000))))).add (((hw 361).mul hz.cube).div (hw 2400)) |>.add
    ((hh.add hz).mul (hj.sub ((Box.one_holds.sub hh).div (hw 2))).sq)

lemma rBox_holds (hz : Z.Holds z) (hh : H.Holds h) (hj : J.Holds j) :
    (rBox Z H J).Holds (R z h j) := by
  have hb := (hj.add hh).add hz
  have hv := (Box.one_holds.sub hz).sub hj
  have hc := hh.add hz
  exact (Box.zero_holds.top (((hc.mul hv).sub (hh.mul hb)).top
    (hc.mul ((hv.add ((Box.ofNat_holds 2).mul hz)).sub hb)))).top
    (((Box.ofNat_holds 4).mul hz).mul (hj.sq.add (hc.mul (((Box.ofNat_holds 2).mul hz).sub hh))))

lemma cBox_holds (hz : Z.Holds z) (hh : H.Holds h) (hs : S.Holds s) :
    (cBox Z H S).Holds (C z h s) :=
  (hh.mul (hh.add hz)).add (hs.mul hz.sq)

lemma Region.bounds (a:Region z h s) :
    0<h ∧ h<z ∧ 0<s := by
  rcases a with h₀|h₀|h₀|h₀|h₀|h₀ <;>
    rcases h₀ with ⟨hl,_,hh,hu,rfl⟩ <;> constructor <;> (try constructor) <;> linarith

namespace Feasible
variable (a:Feasible z h s i j)
include a

lemma ipos : 0 < i := a.region.bounds.1.trans ((a.region.bounds.2.1).trans_le a.ilower)

lemma positive : 0<R z h j := by
  obtain ⟨hh,hz,_⟩ := a.region.bounds
  have hp := hh.trans hz
  have hf : 0<2*z-h := by linarith only [hz,hp]
  exact lt_of_lt_of_le (mul_pos (by positivity) (show 0<F z h j by unfold F;positivity))
    (le_max_right _ _)

lemma jm : 4*C z h s ≤ j*(1-2*h-z-j)^2 := by
  have he := a.nonneg
  unfold W at he
  linarith only [he,mul_nonneg a.jpos.le (sq_nonneg (1-2*h-z-j-2*i))]

lemma vertex (hx:1-2*h-z-j<2*z) : C z h s ≤ j*z*(1-2*h-z-j-z) := by
  have he := a.nonneg
  unfold W at he
  linarith only [he,mul_nonneg (mul_nonneg a.jpos.le (sub_nonneg.mpr a.ilower))
    (show 0 ≤ i+z-(1-2*h-z-j) by linarith only [hx,a.ilower])]

end Feasible
end Colouring.Continuum.Residual.Euler
