module

public import StrictNullBudget
public import TreeCut

@[expose] public section


/-! E06 and P02. Shared endpoint, width and interior estimates. The
upper contribution is charged to W in the improved interior bound. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule} {k : ℝ} {w : I}

def directed (k : ℝ) (w : I) := (Sharp.binary gamma (1-2*(w:ℝ))-Sharp.binary gamma k)/2

lemma directed_bound (hk : Sharp.BinaryMinimum gamma k) (w : I) :
    2*((1-k)/2-(w:ℝ))^2*Sharp.cutCurvature (1-2*(w:ℝ)) (1-2*((1-k)/2)) ≤ directed k w := by
  let x := 1-2*(w:ℝ)
  have he := hk.stationary
  have hp : 0 ≤ x^2+2*x*k+3*k^2 := by linarith only [sq_nonneg (x+k),sq_nonneg k]
  have hl := mul_le_mul_of_nonneg_right
    (show 0.272 ≤ 2/3 - 64*gamma by linarith only [true_coefficient_bounds.2]) hp
  have hd : ((x-k)/2)^2*(1-x-2*k+0.272*(x^2+2*x*k+3*k^2)) ≤
      Sharp.binary gamma x - Sharp.binary gamma k := by
    unfold Sharp.station at he
    unfold Sharp.binary
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ((x-k)/2)),congrArg ((x-k) * ·) he]
  unfold directed Sharp.cutCurvature
  unfold x at hd
  linarith only [hd]

lemma Budget.q_lt (a : Budget f k) : q f < 0.373 :=
  a.range.high.trans (a.binary.bounds.2.trans (by norm_num))

lemma Budget.w_lt (a : Budget f k) (c : Crossing f w) : (w:ℝ) < 0.373 :=
  lt_of_le_of_lt (show (w:ℝ) ≤ q f from c.hi) a.q_lt

lemma Budget.Tpos (a : Budget f k) : 0 ≤ T₀ f := (clipped_nonneg a.sel).2

lemma Budget.Bpos (a : Budget f k) : 0 ≤ area (flipOuter f) :=
  area_nonneg (flipOuter_meas a.sel.meas) (flipOuter_alt a.sel.alt)
    (flipOuter_minimal a.sel.meas a.sel.min)

lemma Budget.area_upper (a : Budget f k) : area f ≤ W₀ f+u f*(q f-t f) := by
  unfold W₀
  linarith only [mul_nonneg (sub_nonneg.mpr a.unequal.le)
    (div_nonneg a.Tpos (tpos a.sel).le)]

lemma Budget.overflow_cap (a : Budget f k) :
    overflow f ≤ (area f-overflow f)*T₀ f/(u f)^2 :=
  (le_div_iff₀ (sq_pos_of_pos (upos a.sel))).mpr (clipped_overflow a.sel)

lemma Budget.zeroB (a : Budget f k) :
    area (flipOuter f) ≤ T₀ f*(1+(area f-overflow f)/(u f)^2) := by
  rw [mul_add,mul_one,← mul_div_assoc,mul_comm (T₀ f) (area f-overflow f)]
  linarith only [a.overflow_cap,show T₀ f = area (flipOuter f)-overflow f from rfl]

lemma Budget.midω (a : Budget f k) (c : Crossing f w) (h : t f < (w:ℝ)) :
    overflow f ≤ (q f-w)*(T₀ f/u f) := by
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (upos a.sel)).mpr (c.overflow_bound a.sel h)

lemma Budget.midB (a : Budget f k) (c : Crossing f w) (h : t f < (w:ℝ)) :
    area (flipOuter f) ≤ T₀ f*(1+(q f-w)/u f) := by
  rw [mul_add,mul_one,← mul_div_assoc,mul_comm (T₀ f) _,mul_div_assoc]
  linarith only [a.midω c h,show T₀ f = area (flipOuter f)-overflow f from rfl]

lemma Budget.midA (a : Budget f k) (c : Crossing f w) :
    volume.real (traceStrip f w) ≤ W₀ f+u f*((w:ℝ)-t f)+((w:ℝ)+((w:ℝ)-t f))*(q f-w) := by
  have g := c.gone_lower a.sel
  unfold gone at g
  rw [strip_mass a.sel c.hi]
  linarith only [a.area_upper,g]

lemma Budget.midA_lower (a : Budget f k) (c : Crossing f w) (h : t f < (w:ℝ)) :
    ((w:ℝ)-t f)*(u f-T₀ f/t f) ≤ volume.real (traceStrip f w) := by
  have hu : T₀ f/u f ≤ 0.027 :=
    (div_le_iff₀ (upos a.sel)).mpr (by linarith only [a.Wpos,a.total,a.range.room])
  have ht : T₀ f/t f ≤ 0.024 :=
    (div_le_iff₀ (tpos a.sel)).mpr (by linarith only [a.Wpos,a.total,a.range.low])
  have e : 0 ≤ (w:ℝ)-T₀ f/u f-T₀ f/t f := by linarith only [h,hu,ht,a.range.low]
  have g := gone_upper a.sel c.hi
  unfold gone at g
  have r := a.Wpos
  unfold W₀ at r
  rw [strip_mass a.sel c.hi]
  linarith only [r,g,a.midω c h,mul_nonneg (sub_nonneg.mpr (show (w:ℝ) ≤ q f from c.hi)) e]

lemma Budget.top_control (a : Budget f k) :
    H f+T₀ f/u f*W₀ f ≤ 0.13*t f*W₀ f := by
  have h := a.top
  have h₁ : u f ≤ 4*(u f-T₀ f/t f) := by
    have hu : u f ≤ 1 - 2*t f := by unfold u; linarith only [a.unequal]
    linarith only [hu,a.reserve,a.range.low]
  have h₂ := h.trans (div_le_div_of_nonneg_left (sq_nonneg _) (upos a.sel) h₁)
  have hl : (W₀ f+T₀ f)/u f ≤ 0.13*t f := by
    rw [div_le_iff₀ (upos a.sel)]
    linarith only [a.total,mul_le_mul a.range.low.le a.range.room.le
      (by norm_num) (tpos a.sel).le]
  have hp := mul_le_mul_of_nonneg_right hl a.Wpos
  rw [div_mul_eq_mul_div,add_mul,add_div,← sq,← div_mul_eq_mul_div] at hp
  linarith only [h₂,hp]

theorem Budget.interior (a : Budget f k) (c : Crossing f w) (h : t f < (w:ℝ)) :
    0.87*t f*W₀ f+(t f-(q f-t f)-t f*(q f-w)/u f)*T₀ f ≤ G₀ f k := by
  have he : area f-overflow f-u f*(q f-t f) =
      W₀ f-(overflow f+(q f-t f)*(T₀ f/t f)) := by unfold W₀; ring
  have hr := raw_lower a.sel a.binary
  rw [he] at hr
  have ht := tpos a.sel
  have hn := mul_nonneg (div_nonneg a.Tpos (upos a.sel).le)
    (add_nonneg (overflow_pos f) (mul_nonneg (sub_nonneg.mpr a.unequal.le)
      (div_nonneg a.Tpos ht.le)))
  have he₁ : t f*((q f-t f)*(T₀ f/t f)) = (q f-t f)*T₀ f := by
    rw [mul_left_comm,mul_div_cancel₀ _ ht.ne']
  have he₂ : t f*(q f-w)/u f*T₀ f = t f*((q f-w)*(T₀ f/u f)) := by ring
  rw [sub_mul (t f-(q f-t f)),he₂]
  linarith only [hr,hn,a.top_control,he₁,mul_le_mul_of_nonneg_left (a.midω c h) ht.le]

#print axioms directed_bound
#print axioms Budget.interior
end Colouring.Continuum.Intermediate
