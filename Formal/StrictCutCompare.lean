module

public import StrictCutArea
public import StrictChildSurplus
public import ActivePair

@[expose] public section


/-!
E06 and P02. Insert the charged cubic, the paired deletion term and
the shell estimates into the common intermediate comparison. The
ordinary and sharp comparisons will complete the square separately.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule} {k : ℝ} {w : I}

def L₀ (f : Rule) (w : I) := Child.highLoss f w (1-2*(w:ℝ))
def C₀ (f : Rule) (w : I) :=
  Sharp.cutCore (t f) (q f) w (area f) (area (flipOuter f)) (area f-overflow f) (T₀ f)

lemma Budget.Lpos (a : Budget f k) (c : Crossing f w) : 0 ≤ L₀ f w :=
  Child.highLoss_nonneg a.sel.meas
    (unitInterval.coe_lt_one.mp (by linarith only [a.w_lt c])) (by linarith only [a.w_lt c])

lemma Budget.directed_loss (a : Budget f k) (w : I) :
    directed k w+L₀ f w ≤ loss f w := by
  unfold directed L₀ loss
  linarith only [a.binary.attainable.2]

lemma Budget.penalty_cap (a : Budget f k) :
    penalty f 1 * (u f)^2 ≤ (area f-overflow f)*T₀ f := by
  have h₁ := mul_le_mul_of_nonneg_left (clipped_product a.sel) (upos a.sel).le
  have h₂ := mul_le_mul_of_nonneg_left (clipped_overflow a.sel)
    (add_nonneg (qpos a.sel).le (tpos a.sel).le)
  unfold T₀ u at *
  linarith only [h₁,h₂]

theorem Budget.zero (a : Budget f k) (c : Crossing f w) (hw : (w:ℝ) = t f) :
    directed k w ≤ (2*W₀ f+t f*(q f-t f))*area (flipOuter f) +
      t f*(area f-overflow f)*T₀ f/(u f)^2 := by
  have h := a.sel
  have he := compare h c.lo c.hi (by linarith only [a.w_lt c])
  dsimp only at he
  rw [hw,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  have h₁ := c.gone_lower h
  rw [hw,sub_self,sub_zero] at h₁
  have h₂ : kept f w ≤ W₀ f := by
    unfold gone at h₁
    linarith only [h₁,a.area_upper]
  have h₃ : P₂ f w ≤ (t f*(q f-t f)+kept f w)*area (flipOuter f) := by
    have e := P₂_product h.alt w
    rw [strip_mass h c.hi,hw,show w = lowerCut (flipOuter f) from Subtype.ext hw,
      strip_area (flipOuter_meas h.meas) (flipOuter_alt h.alt)
        (flipOuter_minimal h.meas h.min)] at e
    simpa only [show lowerCut (flipOuter f) = w from (Subtype.ext hw).symm] using e
  have h₄ : t f*penalty f 1 ≤ t f*(area f-overflow f)*T₀ f/(u f)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (upos h))]
    linarith only [mul_le_mul_of_nonneg_left a.penalty_cap (tpos h).le]
  have h₅ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (tpos h).le (tpos h).le)
  linarith only [he,h₃,h₄,h₅,mul_le_mul_of_nonneg_right h₂ a.Bpos,
    a.directed_loss w,a.Lpos c]

private lemma sqrt_surplus {w L : ℝ} (hw : w < 0.373) (hl : 0 ≤ L) :
    Real.sqrt ((w-(1-2*w)/8)*L/(1-2*w)) ≤ 1.25*Real.sqrt L := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hl,div_le_iff₀ (by linarith)]
  linarith only [mul_nonneg (show 0 ≤ 1.25^2*(1-2*w)-(w-(1-2*w)/8) by linarith) hl]

lemma Budget.saving (a : Budget f k) (c : Crossing f w) :
    let z := (w:ℝ)-t f
    (w:ℝ)^2*z^2-z*(∫ x in Ioc (lowerCut (flipOuter f)) w, surplus f 1 w x) ≤
      ((w:ℝ)^2/2+(1-2*(w:ℝ))^2/128)*z^2+1.25*z^2*Real.sqrt (L₀ f w) := by
  dsimp only
  have hl := a.w_lt c
  have hu : 0.29 < (w:ℝ) := a.range.low.trans_le c.lo
  have hz : 0 ≤ (w:ℝ)-t f := sub_nonneg.mpr c.lo
  have hs := surplus_sum a.sel (w:=w) (by linarith) c.lo (by linarith)
  dsimp only at hs
  change ((w:ℝ)-t f)*(_-Real.sqrt (((w:ℝ)-(1-2*(w:ℝ))/8)*L₀ f w/(1-2*(w:ℝ)))) ≤ _ at hs
  linarith only [mul_le_mul_of_nonneg_left hs hz,
    mul_le_mul_of_nonneg_left (sqrt_surplus hl (a.Lpos c)) (sq_nonneg ((w:ℝ)-t f))]

theorem Budget.intermediate (a : Budget f k) (c : Crossing f w) (hw : t f < (w:ℝ)) :
    let z := (w:ℝ)-t f
    directed k w + L₀ f w ≤ C₀ f w + z*active f (lowerCut (flipOuter f)) w +
      1.25*z^2*Real.sqrt (L₀ f w) := by
  let z := (w:ℝ)-t f
  have he := compare a.sel c.lo c.hi (by linarith only [a.w_lt c])
  dsimp only at he
  rw [c.no_pair a.sel hw] at he
  have h₁ := mul_le_mul_of_nonneg_left (c.gone_lower a.sel)
    (mul_nonneg w.2.1 (tpos a.sel).le)
  have h₂ : kept f w ≤ area f := by
    have h : 0 ≤ gone f w := by
      rw [gone_integral a.sel c.hi]
      apply setIntegral_nonneg_ae measurableSet_Ico
      filter_upwards [width_range a.sel.meas a.sel.alt a.sel.min] with i hi
      exact fun l => (hi l.2).1
    exact sub_nonneg.mp h
  have hj : (w:ℝ)*penalty f 1+z*cubic f (lowerCut (flipOuter f)) w ≤
      (w:ℝ)*((q f+t f)*(q f-w)+(area f-overflow f)+(w:ℝ)*z)*T₀ f/u f := by
    rw [le_div_iff₀ (upos a.sel),mul_comm]
    exact c.joint_bound a.sel hw
  have hs := a.saving c
  unfold C₀ Sharp.cutCore
  dsimp only at hs ⊢
  unfold z at hj
  unfold u at hj h₁ he
  linarith only [a.directed_loss w,he,h₁,mul_le_mul_of_nonneg_right h₂ a.Bpos,hj,hs]

theorem Budget.ordinary (a : Budget f k) (c : Crossing f w) (hw : t f < (w:ℝ)) :
    let z := (w:ℝ)-t f
    let M := max (1-(w:ℝ)-t f) (t f)
    directed k w ≤ C₀ f w + z*volume.real (traceStrip f w)*(M-t f+area (flipOuter f)/M) + z^4 := by
  have h := Intermediate.ordinary a.sel (by linarith only [a.w_lt c]) c.lo
  have hi := a.intermediate c hw
  dsimp only at h hi ⊢
  have he := sq_nonneg (((w:ℝ)-t f)^2-Real.sqrt (L₀ f w))
  rw [sub_sq,Real.sq_sqrt (a.Lpos c)] at he
  linarith only [hi,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw.le),he,
    show 0 ≤ ((w:ℝ)-t f)^2*Real.sqrt (L₀ f w) by positivity]

#print axioms Budget.zero
#print axioms Budget.ordinary
end Colouring.Continuum.Intermediate
