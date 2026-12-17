module

public import StrictHighPrice

@[expose] public section


/-! P15. Truncation of the exterior missing area at the plateau cut. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
variable {f : Rule} {x y : I}

theorem HighAt.truncated (hy : HighAt f y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hx : 0 < x) :
    (∫ z, D f x z)-outer f x y ≤ baseline f + t f *
      min ((upperTrace f x:ℝ)-q f) (upperCut f-q f) := by
  let L := highRank f
  let S := Iio (lowerCut f)
  let R := Ioo (lowerCut f) L
  let b := S.indicator (fun z => 1-(upperTrace f z:ℝ))
  let v := R.indicator (fun _ => t f)
  have hc : ∀ᵐ z : I, lowerCut f < z → 1-(upperTrace f z:ℝ) ≤ t f :=
    Eventually.of_forall fun _ h' => sub_le_comm.mp (exterior_trace hf ha h h')
  have hl := upper_cut_ge hf ha h
  rcases le_total ((upperTrace f x:ℝ)-q f) (upperCut f-q f) with hu|hu
  · rw [min_eq_left hu]
    exact (hy.missing hf ha h hx hc).2
  rw [min_eq_right hu]
  have hb : Integrable b volume := (int_unit (ma ha) (a_box f)).indicator measurableSet_Iio
  have hv : Integrable v volume := (integrable_const _).indicator measurableSet_Ioo
  have he : (∫ z, b z) = baseline f := integral_indicator measurableSet_Iio
  have hr : (∫ z, v z) = t f*(upperCut f-q f) := by
    dsimp [v]
    rw [integral_indicator (show MeasurableSet R from measurableSet_Ioo),
      setIntegral_const,smul_eq_mul]
    dsimp [R]
    rw [massIoo (show lowerCut f ≤ L from hl),mul_comm]
    rfl
  rw [miss_eq hf,← he,← hr,← integral_add hb hv]
  refine integral_mono_ae (miss_bd hf x y).int (hb.add hv) ?_
  filter_upwards [hy.miss_point hf ha h hx,hc,volume.ae_ne (lowerCut f),
    volume.ae_ne L] with z hz hc' hn hn'
  change missed f x y z ≤ b z+v z
  unfold b v
  rcases lt_or_gt_of_ne hn with l|l
  · rw [indicator_of_mem (show z ∈ S from l),indicator_of_notMem (show z ∉ R from
      fun he => l.not_ge he.1.le),hz.2.2.1 l,add_zero]
  rw [indicator_of_notMem (show z ∉ S from l.not_gt),zero_add]
  rcases lt_or_gt_of_ne hn' with u|u
  · rw [indicator_of_mem (show z ∈ R from ⟨l,u⟩)]
    exact hz.2.1.trans (hc' l)
  rw [indicator_of_notMem (show z ∉ R from fun he => u.not_ge he.2.le)]
  exact hz.2.1.trans (by rw [upper_after_cut ha (x:=z) u]; norm_num)

def highBase (f : Rule) := 4 + baseline f + baseline (flipOuter f)
def rebate (f : Rule) (x : I) := bCut f * V f x - bCut f * V (flipOuter f) x +
    (t f+bCut f)*min (V (flipOuter f) x) (upperCut f-q f)

theorem HighAt.combo_bound (hy : HighAt f y) (hy' : HighAt (flipOuter f) y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hc : ∀ᵐ z : I, upperCut f < (z:ℝ) → bCut f ≤ D f z y)
    (hd : ∀ᵐ z : I, lowerCut (flipOuter f) < z →
      upperCut (flipOuter f) ≤ (upperTrace (flipOuter f) z:ℝ)) :
    ∀ᵐ x : I, x < lowerCut f → x < lowerCut (flipOuter f) →
      (upperTrace (flipOuter f) x:ℝ) ≤ upperCut (flipOuter f) →
      F₂ f x y + F₂ f y x + 2*m₁ f x ≤ highBase f + rebate f x := by
  have hf' := flipOuter_meas hf
  have ha' := flipOuter_alt ha
  have h' := flipOuter_minimal hf h
  filter_upwards [hy.mix_KZ_bound hf ha h hc,hy'.mix_KZ hf' ha' h',volume.ae_ne (0:I)]
    with x h₁ h₂ hx
  intro lx ly hv
  have hx' : 0 < x := lt_of_le_of_ne x.2.1 hx.symm
  have eq := h₂ ly hv
  change K (flipOuter f) x y+Z (flipOuter f) x y =
    2-(∫ z, D f x z)-(∫ z, N f x z) at eq
  rw [N_D hf] at eq
  have hm := hy.truncated hf ha h hx'
  have hn := (hy'.missing hf' ha' h' hx' (hd.mono fun _ e l => sub_le_sub_left (e l) 1)).2
  change _ ≤ baseline (flipOuter f) + bCut f*V f x at hn
  change (∫ z, N f z x)-outer (flipOuter f) x y ≤ _ at hn
  have he : V (flipOuter f) x = (upperTrace f x:ℝ)-q f := rfl
  have hs : max ((upperTrace f x:ℝ)-upperCut f) 0 =
      V (flipOuter f) x - min (V (flipOuter f) x) (upperCut f-q f) := by
    rw [he]
    grind
  have hu := h₁ lx
  rw [hs] at hu
  rw [← F_flip f y x,F₂,F₂,eq,m₁,highBase,rebate,he]
  rw [he] at hu
  linarith only [hu,hm,hn]

#print axioms HighAt.combo_bound
end Colouring.Continuum.Hessian
