module

public import SharpChildTestPoints

@[expose] public section


/-! W13. The terminal comparison uses the true column length and
its upper bound separately, since the latter need not be attained. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B x m ρ π : ℝ}

structure EndpointCaps (z c f j A B x m ρ π : ℝ) : Prop where
  shift : Shift z f j A B x m
  short : x<0.065
  small : x+B/(K z f j-x) < 0.07
  positive : 0 < f-B/ρ
  pay : j*(j-f+x+B/(K z f j-x)) < (j+c)*(f-B/ρ)+π
  low : j-f+x+B/(K z f j-x) < f+ρ
  left : j-f+x+B/(K z f j-x) < j-0.12

lemma Shift.column (d:Shift z f j A B x m) :
    j-m ≤ j-f+x+B/(K z f j-x) := by
  have hh := (le_div_iff₀ (sub_pos.mpr d.high)).mpr ((mul_comm _ _).trans_le d.value)
  linarith only [hh]

lemma Shift.range (d:Shift z f j A B x m) :
    0 < j-f+x+B/(K z f j-x) := (sub_pos.mpr d.below).trans_le d.column

lemma EndpointCaps.thin (d:EndpointCaps z c f j A B x m ρ π) : 0.12 < m :=
  by linarith only [d.shift.column,d.left]

lemma EndpointCaps.room (d:EndpointCaps z c f j A B x m ρ π) :
    j-f+x+B/(K z f j-x) < 1-z-f := by unfold K at *;linarith only [d.left,d.shift.kp']

lemma Shift.bound (d:Shift z f j A B x m) {s:ℝ} (hs:x<s) (hk:s<K z f j) :
    x+B/(K z f j-x) < s+B/(K z f j-s) :=
  add_lt_add_of_lt_of_le hs (div_le_div_of_nonneg_left d.gb (sub_pos.mpr hk)
    (sub_le_sub_left hs.le _))

#print axioms EndpointCaps.thin
#print axioms EndpointCaps.room
end Colouring.Continuum.Residual.Localize.Child
