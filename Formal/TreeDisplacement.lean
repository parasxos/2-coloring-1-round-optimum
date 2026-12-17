module

public import Mathlib

@[expose] public section


/-!
Scalar part of W15, displacement correction R1 through R3.
The quantities in `Top` are the outputs of the analytic steps. Here
`clip` is the integral of min(R,x), `low` and `full` are the integrals
of the weak row inverse over (q,L') and (q,a), `Z` is the integral of
a-r over (q,L'), and `Y` is the integral of (a-r)d on that interval.
No sign is imposed on the difference b-D or on the old correction.
-/

noncomputable section
namespace Colouring.Weighted

structure Top where
  a : ℝ
  c : ℝ
  q : ℝ
  t : ℝ
  b : ℝ
  x : ℝ
  A : ℝ
  B : ℝ
  P : ℝ
  clip : ℝ
  low : ℝ
  full : ℝ
  Z : ℝ
  Y : ℝ

namespace Top

variable (d : Top)

def k := d.a-d.c
def j := d.q-d.c
def f := d.t-d.c
def v := d.a-d.q
def p := d.a-d.t
def K := d.a+d.c-d.q-d.t
def D := d.q-d.t
def ξ := d.b-d.D
def G := (d.c+d.b)*d.x-d.low
def central := d.b*((d.full-d.low)-(d.c+d.b)*(d.v-d.x))
def leftCost := d.b*d.Z-d.Y
def rightCost := d.b*(d.f*(d.p-d.b)-d.B)
def top := d.central-d.leftCost-d.rightCost
def old := d.b*(d.K*(d.D-d.b)-d.A+d.B) + (d.Y-d.b*d.G)

/-- Scalar hypotheses to be discharged by the top integral, the projection
rectangle, the layer identity, the exterior bound, and the W06 comparison. -/
structure Valid : Prop where
  bp : 0 < d.b
  below : d.b < d.j
  ap : 0 ≤ d.A
  Bp : 0 ≤ d.B
  pp : 0 ≤ d.P
  clip_le : d.clip ≤ d.A
  low_le : d.low ≤ (d.c+d.b)*d.x
  low_ge : d.c*d.x ≤ d.low
  layer : d.low = d.q*d.x-d.clip
  total : d.full = d.q*d.v-d.A+d.Z
  cap : d.Y ≤ d.P*d.G
  sign : 0 ≤ d.top

lemma G_eq (h : d.low = d.q*d.x-d.clip) : d.G = d.clip-(d.j-d.b)*d.x := by
  rw [G,h,j]; ring

lemma G_head {R : ℝ} (h : d.low = d.q*d.x-d.clip)
    (hr : d.clip = R+(d.j-d.b)*d.x) : d.G = R := by rw [G_eq d h,hr,add_sub_cancel_right]

lemma central_eq (h : d.full = d.q*d.v-d.A+d.Z) :
    d.central = d.b*((d.j-d.b)*d.v-d.A+d.Z+d.G) := by
  rw [central,h,G,j]; ring

lemma R2 (h : d.full = d.q*d.v-d.A+d.Z) :
    d.top = d.b*(d.K*(d.D-d.b)-d.A+d.B) + (d.Y+d.b*d.G) := by
  rw [top,central_eq d h,leftCost,rightCost,K,D,f,p,j,v]; ring

lemma sign_difference (h : d.full = d.q*d.v-d.A+d.Z) :
    d.top - d.old = 2*d.b*d.G := by rw [R2 d h,old]; ring

lemma old_fails (h : d.full = d.q*d.v-d.A+d.Z) (hb : 0 < d.b) (hg : 0 < d.G) :
    d.old < d.top := by
  have he := d.sign_difference h
  linarith only [he,mul_pos hb hg]

namespace Valid
variable {d} (h : d.Valid)
include h

lemma jp : 0 < d.j := h.bp.trans h.below
lemma gp : 0 ≤ d.G := sub_nonneg.mpr h.low_le
lemma G_le : d.G ≤ d.b*d.x := by rw [G]; linarith only [h.low_ge]
lemma G_area : d.G ≤ d.A-(d.j-d.b)*d.x :=
  (d.G_eq h.layer).trans_le (sub_le_sub_right h.clip_le _)

lemma charged : d.j*d.G ≤ d.b*d.A := by
  linarith only [mul_le_mul_of_nonneg_left h.G_le (sub_nonneg.mpr h.below.le),
    mul_le_mul_of_nonneg_left h.G_area h.bp.le]

theorem R1 :
    d.G = d.clip-(d.j-d.b)*d.x ∧ 0 ≤ d.G ∧
      d.G ≤ min (d.b*d.x) (d.A-(d.j-d.b)*d.x) ∧ d.j*d.G ≤ d.b*d.A :=
  ⟨d.G_eq h.layer,h.gp,le_min h.G_le h.G_area,h.charged⟩

lemma displacement :
    d.K*d.ξ ≤ d.B-d.A + (1+d.P/d.b)*d.G := by
  have hs := h.sign
  rw [R2 d h.total] at hs
  have hb := h.bp
  apply le_of_mul_le_mul_left _ hb
  rw [ξ,mul_add,← mul_assoc d.b _ d.G,mul_add,mul_div_cancel₀ _ hb.ne']
  linarith only [hs,h.cap]

theorem R3 :
    d.K*d.ξ ≤ d.B-d.A + (1+d.P/d.b)*d.G ∧
    d.K*d.ξ ≤ d.B+((d.P+d.b-d.j)/d.j)*d.A := by
  refine ⟨h.displacement,h.displacement.trans ?_⟩
  have hp := mul_le_mul_of_nonneg_left h.charged (add_nonneg h.pp h.bp.le)
  have hj := h.jp
  have hb := h.bp
  field_simp
  linarith only [hp]

end Valid

/-! The two-terminal count uses a distinct combination of terms.
The second and fourth arguments of `hh` are the width a-L' and the
integral of (r-L')₊ below L'. The third is the sum of trace masses. -/
def hh (l T Y : ℝ) :=
  d.k*(d.b+d.a+l) -
    (d.b^2+d.b*l+(T-d.a^2)+d.b*l+d.b*l+(l^2+Y)) + 2*(T+d.b*l)

theorem hh_diff {T Y : ℝ} (h : d.low = d.q*d.x-d.clip)
    (hy : Y = d.A-d.clip+(d.v-d.x)*d.x-d.Z) :
    d.hh (d.v-d.x) (T-d.Z) Y - d.hh d.v T d.A = d.G := by
  rw [hh,hh,hy,d.G_eq h,k,v,j]
  ring

#print axioms Valid.R1
#print axioms R2
#print axioms sign_difference
#print axioms Valid.R3
#print axioms hh_diff
end Top
end Colouring.Weighted
