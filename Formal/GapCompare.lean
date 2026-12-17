module

public import GapJoint

@[expose] public section


/-! A01 and A05. A single intermediate comparison, including the zero
crossing and the empty rectangle case. -/
noncomputable section
namespace Colouring.SmallGap
def bill (q t u w A B j : ℝ) :=
  let z := w-t
  let e := q-w
  let μ := max (1-3*t) 0
  w*t*e*z+A*B+w*(A+j*w*z)*B/u+(w^2/2+(1-2*w)^2/128)*z^2+
    z*(A+w*e)*(μ+B/t)+z^4
end Colouring.SmallGap

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate Removal
variable {f g : Rule} {e X s m w : I} {k j : ℝ} (a : Endpoint f g e X s m)

include a
theorem crossing_bill (hk : Sharp.BinaryMinimum gamma k) (c : Crossing f w)
    (ht : 0.288 < t f) (hq : q f < 0.38)
    (hj : j=1 ∨ (j=0 ∧ cubic f (lowerCut (flipOuter f)) w=0)) :
    directed k w ≤ SmallGap.bill (q f) (t f) (u f) w (area f) (area (flipOuter f)) j := by
  have h := a.active.sel
  have hl : 0.288 < (w:ℝ) := ht.trans_le c.lo
  have hu : (w:ℝ) < 0.38 := lt_of_le_of_lt (show (w:ℝ) ≤ q f from c.hi) hq
  have hz : 0 ≤ (w:ℝ)-t f := sub_nonneg.mpr c.lo
  have hB := (a.active.proj.budgets h).Bp
  have he := compare h c.lo c.hi (by linarith only [hu])
  dsimp only at he
  rw [P₂_zero h c.hi (Eventually.of_forall (a.crossing_left c))] at he
  have hn := mul_le_mul_of_nonneg_left (c.gone_lower h) (mul_nonneg w.2.1 (tpos h).le)
  have he' : directed k w+L₀ f w ≤ loss f w := by
    unfold directed L₀ loss
    linarith only [hk.attainable.2]
  have hb : kept f w ≤ area f := by
    have hg : 0 ≤ gone f w := by
      rw [gone_integral h c.hi]
      apply setIntegral_nonneg_ae measurableSet_Ico
      filter_upwards [width_range h.meas h.alt h.min] with i hi
      exact fun l => (hi l.2).1
    exact sub_nonneg.mp hg
  have ha : active f (lowerCut (flipOuter f)) w ≤
      (area f+(w:ℝ)*(q f-w))*(max (1-3*t f) 0+area (flipOuter f)/t f) := by
    refine (ordinary h (by linarith only [hu]) c.lo).trans ?_
    let M := max (1-(w:ℝ)-t f) (t f)
    have hm : t f ≤ M := le_max_right _ _
    have ht' : 0 < M := (tpos h).trans_le hm
    have hc : M-t f ≤ max (1-3*t f) 0 := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [le_max_left (1-3*t f) 0,hz])
        (by linarith only [le_max_right (1-3*t f) 0])
    have hd : volume.real (traceStrip f w) ≤ area f+(w:ℝ)*(q f-w) := by
      rw [strip_mass h c.hi]
      linarith only [hb]
    exact mul_le_mul hd (add_le_add hc (div_le_div_of_nonneg_left hB (tpos h) hm))
      (add_nonneg (sub_nonneg.mpr hm) (div_nonneg hB ht'.le))
      (measureReal_nonneg.trans hd)
  have hs := crossing_saving h c hl hu
  have hr := a.crossing_joint c hj
  unfold SmallGap.bill
  dsimp only at hs hr ⊢
  linarith only [he',he,hn,mul_le_mul_of_nonneg_right hb hB,hs,hr,
    mul_le_mul_of_nonneg_left ha hz]

#print axioms crossing_bill
end Colouring.Continuum.Endpoint
