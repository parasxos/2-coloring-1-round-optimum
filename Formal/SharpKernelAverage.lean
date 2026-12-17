module

public import SharpKernelInitial
public import StrictLowRow

@[expose] public section


/-! Pairwise inequalities after averaging on genuinely independent low ranks. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open ZPlateau
open Collapse (Bounded)
variable {f : Rule} {s : I} {g i h : I → ℝ} {S T : Set I}

lemma trace_bd (ha : Alternating f) : Bounded (fun x => (upperTrace f x:ℝ)) :=
  Bounded.unit (upperTrace_mono ha).measurable.subtype_val (fun x => (upperTrace f x).2)
lemma V_bd (ha : Alternating f) : Bounded (V f) :=
  (trace_bd (flipOuter_alt ha)).sub (Bounded.const _)
lemma V_mono (ha : Alternating f) : Monotone (V f) :=
  fun _ _ he => sub_le_sub_right (show (_:ℝ) ≤ _ from upperTrace_mono (flipOuter_alt ha) he) _
lemma V_pos (f : Rule) {x : I} (hx : 0 < x) : 0 ≤ V f x :=
  sub_nonneg.mpr (lowerCut_le_upperTrace _ hx)
lemma avg_V_pos (ha : Alternating f) (hg : Law S g) : 0 ≤ avg g (V f) := by
  apply hg.le_avg (V_bd ha).int
  filter_upwards [volume.ae_ne (0:I)] with x hx _
  exact V_pos f (lt_of_le_of_ne x.2.1 hx.symm)

lemma avg_initial_zero (hi : Initial f s) (hg : Law (Iio s) g) :
    avg g (V f) = 0 ∧ avg g (V (flipOuter f)) = 0 := by
  constructor <;> apply integral_eq_zero_of_ae <;> filter_upwards [hi.flat] with x hx
  · by_cases he : x < s
    · simp [V,(hx he).2,t,q]
    rw [hg.supp x he,zero_mul]; rfl
  by_cases he : x < s
  · rw [V,show flipOuter (flipOuter f) = f from rfl,(hx he).1]
    change g x*(q f-q f) = 0
    ring
  rw [hg.supp x he,zero_mul]; rfl

lemma low_self (a : FlatLow f s) (ht : lowerCut (flipOuter f) ≤ lowerCut f)
    (hg : Law (Iio (lowerCut (flipOuter f))) g) :
    2*(1-q f*t f-6*value f+avg g (m₁ f)
      -q f*avg g (V f)-t f*avg g (V (flipOuter f))
      -avg g (V f)*avg g (V (flipOuter f))) ≤ pair f g g := by
  let A := fun x => 1-6*value f+m₁ f x
  let v := fun x => (upperTrace (flipOuter f) x:ℝ)
  let r := fun x => (upperTrace f x:ℝ)
  let L := fun p : P => A p.1 + A p.2 - v p.1*r p.2 - r p.1*v p.2
  have ha : Bounded A := (Bounded.const _).add (m₁_bd a.meas)
  have hv : Bounded v := trace_bd a.flip.alt
  have hr : Bounded r := trace_bd a.alt
  have i₁ := (ha.comp (measurable_fst (β:=I))).add (ha.comp measurable_snd)
  have i₂ := (hv.comp (measurable_fst (β:=I))).mul (hr.comp measurable_snd)
  have i₃ := (hr.comp (measurable_fst (β:=I))).mul (hv.comp measurable_snd)
  have he : (∫ p : P, g p.1*g p.2*L p) ≤ pair f g g := by
    refine hg.compare hg ((i₁.sub i₂).sub i₃).int (kernel_int a.meas) ?_
    have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
    filter_upwards [low_F a,mp.quasiMeasurePreserving.ae (low_F a)] with p hp hp'
    intro l r'
    have h₀ := hp l (lt_of_lt_of_le r' ht)
    have h₁ := hp' r' (lt_of_lt_of_le l ht)
    unfold L A v r kernel
    simp only [Prod.swap] at h₁
    linarith only [h₀,h₁]
  have iw := (hg.bd.comp (measurable_fst (β:=I))).mul (hg.bd.comp measurable_snd)
  have e {b c : I → ℝ} : (∫ p:P, g p.1*g p.2*(b p.1*c p.2)) = avg g b * avg g c := by
    unfold avg
    rw [Measure.volume_eq_prod,← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with p
    ring
  unfold L at he
  simp only [mul_sub] at he
  rw [integral_sub ((iw.mul i₁).sub (iw.mul i₂)).int (iw.mul i₃).int,
    integral_sub (iw.mul i₁).int (iw.mul i₂).int,e,e,separable hg.bd hg.bd ha.int ha.int,
    hg.total] at he
  have h₀ : avg g A = 1-6*value f+avg g (m₁ f) := by
    rw [avg_add hg.bd (integrable_const _) (m₁_int a.meas),avg_const,hg.total,one_mul]
  have h₁ : avg g v = t f + avg g (V f) := by
    change _ = _ + avg g (fun x => v x-t f)
    rw [avg_sub hg.bd hv.int (integrable_const _),avg_const,hg.total]
    ring
  have h₂ : avg g r = q f + avg g (V (flipOuter f)) := by
    change _ = _ + avg g (fun x => r x-q f)
    rw [avg_sub hg.bd hr.int (integrable_const _),avg_const,hg.total]
    ring
  rw [h₀,h₁,h₂] at he
  linarith only [he]

lemma low_initial (a : FlatLow f s) (hi : Initial f s)
    (hg : Law (Iio (lowerCut (flipOuter f))) g) (hi' : Law (Iio s) i)
    {α β : ℝ} (hα : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost f x ≤ α * V f x)
    (hβ : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost (flipOuter f) x ≤ β * V (flipOuter f) x) :
    pair f g i ≤ 2*(1-q f*t f-6*value f)+avg g (m₁ f)+avg i (m₁ f)
      -(q f-α)*avg g (V f)-(t f-β)*avg g (V (flipOuter f)) := by
  let A := fun x => 2*(1-q f*t f-6*value f)+m₁ f x
    -(q f-α)*V f x-(t f-β)*V (flipOuter f) x
  have i₁ := (Bounded.const (X:=I) (2*(1-q f*t f-6*value f))).add (m₁_bd a.meas)
  have i₂ := (Bounded.const (q f-α)).mul (V_bd a.alt)
  have i₃ := (Bounded.const (t f-β)).mul (V_bd a.flip.alt)
  have h₀ : ∀ᵐ p:P, p.2 < s → p.1 < lowerCut f →
      F₂ f p.2 p.1 ≤ 1 - t f*(upperTrace f p.1:ℝ) + rowCost (flipOuter f) p.1 := by
    have hr : ∀ᵐ p:T, p.2.2 < s → (flipOuter f p = true ↔ p.2.1 < lowerTrace f p.1) :=
      reverse_outer.quasiMeasurePreserving.ae hi.bitL
    filter_upwards [initial_F a.flip hr] with p hp hl hr
    rw [← F_flip]
    exact hp hr hl
  have he : pair f g i ≤ avg g A + avg i (m₁ f) := by
    refine pair_le a.meas hg hi' ((i₁.sub i₂).sub i₃).int (m₁_int a.meas) ?_
    filter_upwards [initial_F a hi.bitR,h₀,measurePreserving_fst.quasiMeasurePreserving.ae
      (hα.and hβ)] with p hp hp' hb
    intro l r
    have hh : F₂ f p.1 p.2 ≤ 1-q f*(upperTrace (flipOuter f) p.1:ℝ)+rowCost f p.1 := hp l r
    have hh' := hp' r (lt_of_lt_of_le l hi.sel.orient)
    have hl := hb.1 l
    have hr := hb.2 l
    change _ ≤ β*((upperTrace f p.1:ℝ)-q f) at hr
    change _ ≤ α*((upperTrace (flipOuter f) p.1:ℝ)-t f) at hl
    change kernel f p.1 p.2 ≤ A p.1 + m₁ f p.2
    unfold kernel A V
    rw [show flipOuter (flipOuter f) = f from rfl,show t (flipOuter f)=q f from rfl]
    linarith only [hh,hh',hl,hr]
  unfold A at he
  rw [avg_sub hg.bd (i₁.sub i₂).int i₃.int,avg_sub hg.bd i₁.int i₂.int,
    avg_add hg.bd (integrable_const _) (m₁_int a.meas),avg_const,hg.total,
    avg_smul,avg_smul] at he
  linarith only [he]

#print axioms low_self
#print axioms low_initial
end Colouring.Continuum.Hessian
