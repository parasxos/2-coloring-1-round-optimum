module

public import TreeSpikeTrial

@[expose] public section


/-! The low square bound with the full row cost inside the diagonal
term. The law comparison follows SharpKernelAverage with this added term. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open ZPlateau
open Collapse (Bounded)
variable {f : Rule} {s : I} {g i h : I → ℝ} {S T : Set I}

lemma spike_self {r : I} (a : FlatLow f s)
    (hg : Law (Iio r) g)
    (h : ∀ᵐ p : P, p.1 < r → p.2 < r →
      1-(upperTrace (flipOuter f) p.1:ℝ)*(upperTrace f p.2:ℝ)+rowCost f p.1 ≤ F₂ f p.1 p.2) :
    2*(1-q f*t f-6*value f+avg g (m₁ f)+avg g (rowCost f)
      -q f*avg g (V f)-t f*avg g (V (flipOuter f))
      -avg g (V f)*avg g (V (flipOuter f))) ≤ pair f g g := by
  let A := fun x => 1-6*value f+m₁ f x+rowCost f x
  let v := fun x => (upperTrace (flipOuter f) x:ℝ)
  let r := fun x => (upperTrace f x:ℝ)
  let L := fun p : P => A p.1 + A p.2 - v p.1*r p.2 - r p.1*v p.2
  have ha : Bounded A := ((Bounded.const _).add (m₁_bd a.meas)).add (rowCost_bd a.alt)
  have hv : Bounded v := trace_bd a.flip.alt
  have hr : Bounded r := trace_bd a.alt
  have i₁ := (ha.comp (measurable_fst (β:=I))).add (ha.comp measurable_snd)
  have i₂ := (hv.comp (measurable_fst (β:=I))).mul (hr.comp measurable_snd)
  have i₃ := (hr.comp (measurable_fst (β:=I))).mul (hv.comp measurable_snd)
  have he : (∫ p : P, g p.1*g p.2*L p) ≤ pair f g g := by
    refine hg.compare hg ((i₁.sub i₂).sub i₃).int (kernel_int a.meas) ?_
    have mp : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
    filter_upwards [h,mp.quasiMeasurePreserving.ae (h)] with p hp hp'
    intro l r'
    have h₀ := hp l r'
    have h₁ := hp' r' l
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
  have h₀ : avg g A = 1-6*value f+avg g (m₁ f)+avg g (rowCost f) := by
    have hc : Integrable (fun x => 1-6*value f+m₁ f x) volume :=
      ((Bounded.const (1-6*value f)).add (m₁_bd a.meas)).int
    rw [avg_add hg.bd hc (rowCost_bd a.alt).int,avg_add hg.bd (integrable_const _) (m₁_int a.meas),avg_const,hg.total,one_mul]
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

lemma spike_initial (a : FlatLow f s) (hi : Initial f s)
    (hg : Law (Iio (lowerCut (flipOuter f))) g) (hi' : Law (Iio s) i)
    (hβ : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost (flipOuter f) x ≤ 0 * V (flipOuter f) x) :
    pair f g i ≤ 2*(1-q f*t f-6*value f)+avg g (m₁ f)+avg i (m₁ f)
      -q f*avg g (V f)-t f*avg g (V (flipOuter f))+avg g (rowCost f) := by
  let A := fun x => 2*(1-q f*t f-6*value f)+m₁ f x
    -q f*V f x-t f*V (flipOuter f) x+rowCost f x
  have i₁ := (Bounded.const (X:=I) (2*(1-q f*t f-6*value f))).add (m₁_bd a.meas)
  have i₂ := (Bounded.const (q f)).mul (V_bd a.alt)
  have i₃ := (Bounded.const (t f)).mul (V_bd a.flip.alt)
  have i₄ := rowCost_bd a.alt
  have h₀ : ∀ᵐ p:P, p.2 < s → p.1 < lowerCut f →
      F₂ f p.2 p.1 ≤ 1 - t f*(upperTrace f p.1:ℝ) + rowCost (flipOuter f) p.1 := by
    have hr : ∀ᵐ p:T, p.2.2 < s → (flipOuter f p = true ↔ p.2.1 < lowerTrace f p.1) :=
      reverse_outer.quasiMeasurePreserving.ae hi.bitL
    filter_upwards [initial_F a.flip hr] with p hp hl hr
    rw [← F_flip]
    exact hp hr hl
  have he : pair f g i ≤ avg g A + avg i (m₁ f) := by
    refine pair_le a.meas hg hi' (((i₁.sub i₂).sub i₃).add i₄).int (m₁_int a.meas) ?_
    filter_upwards [initial_F a hi.bitR,h₀,measurePreserving_fst.quasiMeasurePreserving.ae hβ]
      with p hp hp' hb
    intro l r
    have hh : F₂ f p.1 p.2 ≤ 1-q f*(upperTrace (flipOuter f) p.1:ℝ)+rowCost f p.1 := hp l r
    have hh' := hp' r (lt_of_lt_of_le l hi.sel.orient)
    have hr := hb l
    change kernel f p.1 p.2 ≤ A p.1 + m₁ f p.2
    unfold kernel A V
    rw [show flipOuter (flipOuter f) = f from rfl,show t (flipOuter f)=q f from rfl]
    linarith only [hh,hh',hr]
  unfold A at he
  rw [avg_add hg.bd ((i₁.sub i₂).sub i₃).int i₄.int,
    avg_sub hg.bd (i₁.sub i₂).int i₃.int,avg_sub hg.bd i₁.int i₂.int,
    avg_add hg.bd (integrable_const _) (m₁_int a.meas),avg_const,hg.total,
    avg_smul,avg_smul] at he
  linarith only [he]

#print axioms spike_self
#print axioms spike_initial
end Colouring.Continuum.Hessian
