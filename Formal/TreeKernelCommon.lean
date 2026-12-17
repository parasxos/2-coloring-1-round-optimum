module

public import StrictKernelIntegrals
public import TreeTerminalColumn

@[expose] public section


/-! Regular sections of the terminal class. The estimates in this
file work for either orientation. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau Collapse

variable {f : Rule} {s m y : I}

lemma W_one {i j k : I} (h : f (i,j,k) = true) : W f i j k = 1 :=
  indicator_of_mem (show (i,j,k) ∈ event f from h) _
lemma W_zero {i j k : I} (h : f (i,j,k) ≠ true) : W f i j k = 0 :=
  indicator_of_notMem (show (i,j,k) ∉ event f from h) _

lemma N_integral (hf : Measurable f) (i j : I) : (∫ z, W f z i j) = N f i j :=
  BasePair.incoming_bits hf (i,j)
lemma D_integral (hf : Measurable f) (i j : I) : (∫ z, W f i j z) = D f i j :=
  BasePair.out_bits hf (i,j)

lemma N_D (hf : Measurable f) (i : I) : (∫ z, N f i z) = ∫ z, D f z i := by
  simp_rw [← N_integral hf,← D_integral hf]
  exact integral_integral_swap (f:=fun a b => W f b i a)
    ((bbits hf).comp (by fun_prop)).int

lemma outer_flip (f : Rule) (x y : I) : outer (flipOuter f) y x = outer f x y := by
  rw [outer,outer,← (show MeasurePreserving (Prod.swap : I×I → I×I) volume volume from
    Measure.measurePreserving_swap).integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm]
  rfl

lemma F_flip (f : Rule) (x y : I) : F₂ (flipOuter f) y x = F₂ f x y := by
  unfold F₂
  rw [outer_flip]
  have hk : K (flipOuter f) y x = K f x y := by
    change N f x y + D f x y - N f x y*D f x y - charge (flipOuter f) y x -
      charge f x y = K f x y
    unfold K
    ring
  have hz : Z (flipOuter f) y x = Z f x y := by
    apply integral_congr_ae
    filter_upwards with i
    change W f x i y * (1-D f i y-N f x i) = _
    ring
  rw [hk,hz]

structure HighAt (f : Rule) (y : I) : Prop where
  right : ∀ᵐ p : I×I, f (p.1,p.2,y) = true ↔ p.2 < upperTrace f p.1
  center : ∀ᵐ p : I×I, f (p.1,y,p.2) = true ↔ threshold f p = 1

theorem regular_high (a : Terminal f m) :
    ∀ᵐ y : I, m < y → HighAt f y ∧ HighAt (flipOuter f) y := by
  have mr : MeasurePreserving (fun p : I × I × I => (p.2.1,p.2.2,p.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have mc : MeasurePreserving (fun p : I × I × I => (p.2.1,p.1,p.2.2)) volume volume :=
    volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id volume)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
        volume_preserving_prodAssoc))
  have hr := mr.quasiMeasurePreserving.ae a.bitR
  have hc := mc.quasiMeasurePreserving.ae a.bitC
  have hl := a.bitL
  rw [Measure.volume_eq_prod] at hr hc hl
  have ms : MeasurePreserving (Prod.swap : I×I → I×I) volume volume := Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod hr,Measure.ae_ae_of_ae_prod hc,
    Measure.ae_ae_of_ae_prod hl] with y hy hz hx
  intro hm
  exact ⟨⟨hy.mono fun _ hr => hr hm,hz.mono fun _ hr => hr hm⟩,
    ⟨(ms.quasiMeasurePreserving.ae hx).mono fun _ hr => hr hm,
      (ms.quasiMeasurePreserving.ae hz).mono fun _ hr => hr hm⟩⟩

theorem full_after (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : I, x < lowerCut f → ∀ᵐ z : I, upperTrace f x < z → N f x z = 1 := by
  have he := trace_zero_degree hf ha h
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  intro l
  filter_upwards [hx] with z hz
  intro hr
  have hp := (hz.1 (after_zero_above ha hr 0)).1
  change N f x z = 1-(lowerTrace f x:ℝ) at hp
  simpa [trace_below_cut hf ha h l] using hp

theorem HighAt.zero (hy : HighAt f y) (hf : Measurable f) (ha : Alternating f) :
    ∀ᵐ z : I, (z:ℝ) < upperCut f → D f z y = 0 := by
  have he := hy.center
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz
  intro h
  rw [← D_integral hf]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz,volume.ae_ne (1:I)] with w hw hn
  exact W_zero fun hc =>
    ((threshold_le_upperTrace f z (lt_of_le_of_ne w.2.2 hn)).trans_lt
      (upper_before_cut ha h)).ne (hw.mp hc)

theorem HighAt.sections (hy : HighAt f y) :
    ∀ᵐ x : I, (∀ᵐ z : I, f (x,z,y) = true ↔ z < upperTrace f x) ∧
      (x < lowerCut f → ∀ᵐ z : I, f (z,x,y) = true) := by
  have he := hy.right
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)] with x hx hy'
  refine ⟨hx,fun l => ?_⟩
  filter_upwards [hy',volume.ae_ne (0:I)] with z hz hn
  exact hz.mpr (l.trans_le (lowerCut_le_upperTrace _ (lt_of_le_of_ne z.2.1 (Ne.symm hn))))

end Colouring.Continuum.Hessian
