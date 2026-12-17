module

public import GapBill

@[expose] public section


/-! A01 and A05. Conservative curvature at t and the full two-sided
crossing comparison. -/
noncomputable section
namespace Colouring.SmallGap
def curvature (t : ℝ) :=
  let k := 1-2*t
  2*(1/4-(k+2*0.256)/4+0.068*(k^2+2*k*0.254+3*0.254^2))

lemma first {t : ℝ} (h : 0.288 ≤ t) : 0.112 ≤ curvature t := by
  unfold curvature
  dsimp only
  linarith only [h,sq_nonneg (t-0.288)]
lemma second {t : ℝ} (h : 0.36 ≤ t) : 0.16 ≤ curvature t := by
  unfold curvature
  dsimp only
  linarith only [h,sq_nonneg (t-0.36)]
lemma mono {t w : ℝ} (ht : 0.288 < t) (h : t ≤ w) (_hu : w < 0.38) : curvature t ≤ curvature w := by
  unfold curvature
  dsimp only
  linarith only [h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t+w+0.5 by linarith)]
end Colouring.SmallGap
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate Removal
variable {f g : Rule} {e X s m w : I} {k j : ℝ} (a : Endpoint f g e X s m)

open SmallGap

lemma curved (hk : Sharp.BinaryMinimum gamma k) (c : Crossing f w)
    (ht : 0.288 < t f) (hq : q f < 0.38) :
    curvature (t f)*(max ((1-k)/2-(w:ℝ)) 0)^2 ≤ directed k w := by
  have hw : (w:ℝ)<0.38 := lt_of_le_of_lt (show (w:ℝ) ≤ q f from c.hi) hq
  have hl : 0.254 ≤ k := by linarith only [hk.bounds.2]
  have hu : k ≤ 0.256 := by linarith only [hk.bounds.1]
  have he : curvature (t f) ≤ 2*Sharp.cutCurvature (1-2*(w:ℝ)) (1-2*((1-k)/2)) := by
    refine (SmallGap.mono ht (show t f ≤ (w:ℝ) from c.lo) hw).trans ?_
    unfold curvature Sharp.cutCurvature
    dsimp only
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-2*(w:ℝ) by linarith),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.254) hl 2]
  have hs : (max ((1-k)/2-(w:ℝ)) 0)^2 ≤ ((1-k)/2-(w:ℝ))^2 := by
    rcases le_total ((1-k)/2-(w:ℝ)) 0 with h|h
    · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h]
  linarith only [directed_bound hk w,mul_le_mul_of_nonneg_right he (sq_nonneg ((1-k)/2-(w:ℝ))),
    mul_le_mul_of_nonneg_left hs (le_trans (by norm_num : (0:ℝ) ≤ 0.112) (SmallGap.first ht.le))]

include a
theorem crossing_cost (hk : Sharp.BinaryMinimum gamma k) (c : Crossing f w)
    (ht : 0.33 < t f) (hq : q f < 0.38) (_hd : q f-t f < 0.02)
    (hj : j=1 ∨ (j=0 ∧ cubic f (lowerCut (flipOuter f)) w=0)) :
    let z := (w:ℝ)-t f
    let D := q f-t f
    let A := area f
    let B := area (flipOuter f)
    let k' := 1-2*t f
    2*(1/4-(k'+2*0.256)/4+0.068*(k'^2+2*k'*0.254+3*0.254^2))*
        (max ((1-k)/2-(w:ℝ)) 0)^2 ≤
      (1+q f/u f+D/t f)*A*B+(j*(q f)^2/u f+q f*D/t f)*z*B+
      max (u f+D-t f) 0*z*(A+q f*D)+
      ((q f)^2/2+k'^2/128+D^2)*z^2+z*(D-z)*q f*t f := by
  have ht' : 0.288 < t f := by linarith only [ht]
  have d := a.active.proj.budgets a.active.sel
  have hp : 0 ≤ j := by rcases hj with h|⟨h,_⟩ <;> linarith
  have r : Window (q f) (t f) (u f) w (area f) (area (flipOuter f)) j :=
    ⟨ht',c.lo,c.hi,hq,rfl,d.Ap,d.Bp,hp⟩
  refine (curved hk c ht' hq).trans ((a.crossing_bill hk c ht' hq hj).trans (r.collect.trans ?_))
  rw [show u f+(q f-t f)-t f = 1-3*t f by unfold u; ring]
  linarith only [mul_le_mul_of_nonneg_left r.qe (mul_nonneg (le_max_right (1-3*t f) 0) r.zp)]

#print axioms curved
#print axioms crossing_cost
end Colouring.Continuum.Endpoint
