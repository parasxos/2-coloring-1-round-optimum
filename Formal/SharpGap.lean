module

public import Mathlib

@[expose] public section


/-!
Scalar exclusion in all five boxes of reports/joint-child-zero.md §3,
after the rank reversal in commit 4c53601. Analytic integration and
a uniform bound replace the 32-term sums of verification/joint_cubic_zero.py.
The two marked-pair estimates and the high-child deficit estimate
are explicit hypotheses of the exclusion theorem below.
-/

open MeasureTheory Set intervalIntegral
namespace Colouring.Sharp
noncomputable section

/-- Auxiliary integral from the triangle estimate. -/
def triangleJ (q t : ℝ) : ℝ :=
  (∫ x in (0.70-q)..(1-q), x^2/(x-(1-2*t))^2) / (1-2*q)

private theorem triangle_integral {c y : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.28)
    (hy : 0.056 ≤ y-c) :
    (∫ x in y..(y+0.30), x^2/(x-c)^2) ≤ 2.64 := by
  let F := fun x => x+2*c*Real.log (x-c) - c^2/(x-c)
  have he : ∀ x ∈ uIcc y (y+0.30), 0 < x-c := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    linarith [hx.1]
  have hcont : ContinuousOn (fun x => x^2/(x-c)^2) (uIcc y (y+0.30)) :=
    (continuousOn_id.pow 2).div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun x hx => pow_ne_zero 2 (he x hx).ne')
  have hd : ∀ x ∈ uIcc y (y+0.30), HasDerivAt F (x^2/(x-c)^2) x := by
    intro x hx
    have hh := (he x hx).ne'
    have h := (hasDerivAt_id' x).sub_const c
    convert ((hasDerivAt_id' x).add ((h.log hh).const_mul (2*c))).sub
      ((hasDerivAt_const x (c^2)).div h hh) using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have ha : 0 < y-c := by linarith
  have hb : 0 < y+0.30-c := by linarith
  have hl : Real.log (y+0.30-c) - Real.log (y-c) ≤ 2 := by
    rw [← Real.log_div hb.ne' ha.ne', Real.log_le_iff_le_exp (by positivity),
      show (2:ℝ) = 1+1 by norm_num, Real.exp_add, div_le_iff₀ ha]
    have h0 : (7:ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
    linarith [mul_lt_mul_of_pos_right h0 ha]
  have hi : c^2/(y-c) - c^2/(y+0.30-c) ≤ 1.22 := by
    rw [div_sub_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
    have h0 := mul_self_le_mul_self hc hc'
    have h1 := mul_le_mul hy (show 0.356 ≤ y+0.30-c by linarith)
      (by norm_num) ha.le
    linarith
  unfold F
  linarith [mul_le_mul_of_nonneg_left hl hc]

theorem triangleJ_le {q t : ℝ} (ht : 0.36 ≤ t) (htq : t ≤ q)
    (hq : q ≤ 0.38) (hd : q-t ≤ 0.004) : triangleJ q t ≤ 11 := by
  have hh := triangle_integral (c := 1-2*t) (y := 0.70-q)
    (by linarith) (by linarith) (by linarith)
  rw [show 0.70-q+0.30 = 1-q by ring] at hh
  unfold triangleJ
  exact (div_le_iff₀ (by linarith : 0 < 1-2*q)).mpr (by linarith)

def loss (D E : ℝ) : ℝ := 0.9*E^2 + 1.25*D*E + 0.145*D^2

def margin (t : ℝ) : ℝ := 0.30*(1-t) - 0.045 - 1/4 + t^2

def error (D E : ℝ) : ℝ :=
  0.30*D + 0.00185 + (0.64*E+0.38^2*D)/0.09 + Real.sqrt (11*loss D E)

def Boxes (t D E : ℝ) : Prop :=
  (0.360 ≤ t ∧ D ≤ 0.004 ∧ E ≤ 0.0010) ∨
  (0.365 ≤ t ∧ D ≤ 0.003 ∧ E ≤ 0.0013) ∨
  (0.360 ≤ t ∧ D ≤ 0.002 ∧ E ≤ 0.0013) ∨
  (0.365 ≤ t ∧ D ≤ 0.002 ∧ E ≤ 0.0015) ∨
  (0.364 ≤ t ∧ D ≤ 0.003 ∧ E ≤ 0.00142)

private theorem smaller_error {t D E t₀ D₀ E₀ : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (ht₀ : 0.36 ≤ t₀)
    (hh : t₀ ≤ t ∧ D ≤ D₀ ∧ E ≤ E₀)
    (hb : error D₀ E₀ + 0.00011 < margin t₀) :
    error D E + 0.00011 < margin t := by
  obtain ⟨ht',hd',he'⟩ := hh
  have hm : margin t₀ ≤ margin t := by unfold margin; nlinarith
  have hl : 11*loss D E ≤ 11*loss D₀ E₀ := by
    unfold loss
    gcongr
    linarith
  unfold error at *
  have hs := Real.sqrt_le_sqrt hl
  apply lt_of_le_of_lt _ (hb.trans_le hm)
  gcongr

theorem boxes_margin {t D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : Boxes t D E) : error D E + 0.00011 < margin t := by
  rcases h with h | h | h | h | h
  all_goals
    refine smaller_error hd he ?_ h ?_
    · norm_num
    · unfold error margin loss
      rw [← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', Real.sqrt_lt] <;> norm_num

def penalty (q c θ : ℝ) : ℝ :=
  (c+θ) * (max (c+θ-(0.70-q)) 0)^2 / (2*θ)

/-- Choices after the Hessian conclusion. In the first case all low
columns miss length at least t, independent of how the widths start.
In the second case the low rectangle is entirely zero. -/
def Orientation (q t E Q G c θ : ℝ) : Prop :=
  (Q = t ∧ G ≤ (1-q)*E+q*t*(q-t) ∧ c = 1-q-t ∧ θ = 0.09) ∨
  (Q = q ∧ G = 0 ∧ c = 1-2*t ∧ θ = 0.085)

private theorem orientation_error {q t E Q G c θ : ℝ}
    (ht : 0.36 ≤ t) (htq : t ≤ q) (hq : q ≤ 0.38) (hd : q-t ≤ 0.004)
    (he : 0 ≤ E) (ho : Orientation q t E Q G c θ) :
    t ≤ Q ∧ Q ≤ q ∧ penalty q c θ ≤ 0.00185 ∧
      G/θ ≤ (0.64*E+0.38^2*(q-t))/0.09 := by
  have hd0 := sub_nonneg.mpr htq
  rcases ho with ⟨hQ,hG,rfl,rfl⟩ | ⟨hQ,rfl,rfl,rfl⟩ <;> subst Q
  · refine ⟨le_rfl,htq,?_,?_⟩
    · have h : max (1-q-t+0.09-(0.70-q)) 0 ≤ 0.03 := max_le (by linarith) (by norm_num)
      unfold penalty
      have hh := mul_le_mul (show 1-q-t+0.09 ≤ 0.37 by linarith)
        (pow_le_pow_left₀ (le_max_right _ _) h 2) (sq_nonneg _) (by norm_num)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · have h := mul_le_mul_of_nonneg_right (show q*t ≤ 0.38^2 by nlinarith) hd0
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith [mul_le_mul_of_nonneg_right (show 1-q ≤ 0.64 by linarith) he]
  · refine ⟨htq,le_rfl,?_,by rw [zero_div]; positivity⟩
    have h : max (1-2*t+0.085-(0.70-q)) 0 ≤ 0.029 := max_le (by linarith) (by norm_num)
    unfold penalty
    have hh := mul_le_mul (show 1-2*t+0.085 ≤ 0.365 by linarith)
      (pow_le_pow_left₀ (le_max_right _ _) h 2) (sq_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith

private theorem endpoint_margin {q t Q Y : ℝ} (ht : 0.36 ≤ t)
    (htQ : t ≤ Q) (hQq : Q ≤ q) (hq : q ≤ 0.38) (hy : Y ≤ 1-Q) :
    margin t - 0.30*(q-t) ≤
      0.30*min Y (1-q) - 0.045 - (Q*(Y-t) + (max (Y-Q) 0)^2/4) := by
  have hm : Y-(q-Q) ≤ min Y (1-q) := le_min (by linarith) (by linarith)
  have he : max (Y-Q) 0 ≤ 1-2*Q := max_le (by linarith) (by linarith)
  have hs := pow_le_pow_left₀ (le_max_right _ _) he 2
  have hp := mul_le_mul_of_nonneg_left hy (show 0 ≤ Q-0.30 by linarith)
  have hv := mul_le_mul_of_nonneg_right htQ (show 0 ≤ t by linarith)
  unfold margin
  linarith

/-- Separation by more than 0.00011 between the lower and upper
marked-pair estimates in both orientations. -/
theorem triangle_gap {q t E Q G c θ L Y : ℝ} (htq : t ≤ q) (hq : q ≤ 0.38)
    (he : 0 ≤ E) (hbox : Boxes t (q-t) E)
    (ho : Orientation q t E Q G c θ) (hy : Y ≤ 1-Q)
    (hl : 0 ≤ L) (hl' : L ≤ loss (q-t) E) :
    Q*(Y-t) + (max (Y-Q) 0)^2/4 + 0.00011 <
      0.30*min Y (1-q) - 0.045 - penalty q c θ - G/θ - Real.sqrt (L*triangleJ q t) := by
  have hh : 0.36 ≤ t ∧ q-t ≤ 0.004 := by
    rcases hbox with h | h | h | h | h <;> obtain ⟨h0,h1,_⟩ := h <;> constructor <;> linarith
  obtain ⟨hQ,hQ',hp,hg⟩ := orientation_error hh.1 htq hq hh.2 he ho
  have hj := triangleJ_le hh.1 htq hq hh.2
  have hs : Real.sqrt (L*triangleJ q t) ≤ Real.sqrt (11*loss (q-t) E) := by
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_left hj hl]
  have hm := boxes_margin (sub_nonneg.mpr htq) he hbox
  have hm' := endpoint_margin hh.1 hQ hQ' hq hy
  unfold error at hm
  linarith only [hm,hm',hs,hp,hg]

/-- Equations (2), (6), and (7) of the corrected single-rank comparison
cannot all hold for an active pair inside a listed box. -/
theorem no_active_pair {q t E Q G c θ L Y I : ℝ} (htq : t ≤ q) (hq : q ≤ 0.38)
    (he : 0 ≤ E) (hbox : Boxes t (q-t) E)
    (ho : Orientation q t E Q G c θ) (hy : Y ≤ 1-Q)
    (hl : 0 ≤ L) (hl' : L ≤ loss (q-t) E)
    (lo : 0.30*min Y (1-q) - 0.045 - penalty q c θ - G/θ - Real.sqrt (L*triangleJ q t) ≤ I)
    (hi : I ≤ Q*(Y-t) + (max (Y-Q) 0)^2/4) : False := by
  linarith only [triangle_gap htq hq he hbox ho hy hl hl', lo, hi]

end
end Colouring.Sharp
