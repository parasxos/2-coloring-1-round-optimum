module

public import TreeKernelCommon

@[expose] public section


/-! The two nonadjacent exterior slots have a common missing part.
Below the lower cut the missing part is the whole tail. Above it the
additional length can only come from the active portion of the row. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau Collapse

variable {f : Rule} {x y : I}

def missed (f : Rule) (x y z : I) := ∫ w, W f x z w * (1-W f z w y)
def baseline (f : Rule) := ∫ z in Iio (lowerCut f), 1-(upperTrace f z:ℝ)

lemma miss_bd (hf : Measurable f) (x y : I) : Bounded (missed f x y) :=
  Bounded.row (g:=fun p : I×I => W f x p.1 p.2 * (1-W f p.1 p.2 y))
    (((bbits hf).comp (by fun_prop)).mul ((Bounded.const 1).sub ((bbits hf).comp (by fun_prop))))

lemma miss_eq (hf : Measurable f) (x y : I) :
    (∫ z, D f x z) - outer f x y = ∫ z, missed f x y z := by
  let g := fun p : I×I => W f x p.1 p.2
  let r := fun p : I×I => W f p.1 p.2 y
  have hg : Bounded g := (bbits hf).comp (by fun_prop)
  have hr : Bounded r := (bbits hf).comp (by fun_prop)
  have he : (∫ z, D f x z) = ∫ p, g p := by
    rw [Measure.volume_eq_prod,integral_prod g]
    · simp_rw [← D_integral hf]
      rfl
    rw [← Measure.volume_eq_prod]
    exact hg.int
  rw [he,outer,← integral_sub hg.int (hg.mul hr).int]
  have hw : (fun p => g p - g p * r p) = fun p => g p*(1-r p) := by
    funext p; ring
  change (∫ p, g p - g p*r p) = _
  rw [hw,Measure.volume_eq_prod,integral_prod]
  · rfl
  rw [← Measure.volume_eq_prod]
  exact (hg.mul ((Bounded.const 1).sub hr)).int

lemma HighAt.miss_point (hy : HighAt f y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hx : 0 < x) :
    ∀ᵐ z : I, 0 ≤ missed f x y z ∧ missed f x y z ≤ 1-(upperTrace f z:ℝ) ∧
      (z < lowerCut f → missed f x y z = 1-(upperTrace f z:ℝ)) ∧
      (upperTrace f x < z → missed f x y z = 0) := by
  have hr := hy.right
  rw [Measure.volume_eq_prod] at hr
  filter_upwards [Measure.ae_ae_of_ae_prod hr,full_after hf ha h,
    volume.ae_ne (0:I)] with z hz hh hn
  let g := fun w => W f x z w * (1-W f z w y)
  have hg : Bounded g := ((bbits hf).comp (by fun_prop)).mul
    ((Bounded.const 1).sub ((bbits hf).comp (by fun_prop)))
  have hp (w : I) : 0 ≤ g w := mul_nonneg (bits_bounds _ _).1 (sub_nonneg.mpr (bits_bounds _ _).2)
  have he : (∫ w, (Ioi (upperTrace f z)).indicator (1:I → ℝ) w) = 1-(upperTrace f z:ℝ) := by
    rw [integral_indicator_one measurableSet_Ioi,measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f z).2.2)]
  refine ⟨integral_nonneg hp,?_,?_,?_⟩
  · rw [← he]
    apply integral_mono_ae hg.int ((integrable_const _).indicator measurableSet_Ioi)
    filter_upwards [hz,volume.ae_ne (upperTrace f z)] with w hw hw'
    unfold g
    rcases lt_or_gt_of_ne hw' with l|l
    · rw [W_one (hw.mpr l),sub_self,mul_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [W_zero (mt hw.mp l.not_gt),sub_zero,mul_one,indicator_of_mem
      (show w ∈ Ioi (upperTrace f z) from l)]
    exact (bits_bounds _ _).2
  · intro l
    rw [← he]
    apply integral_congr_ae
    filter_upwards [hz,hh l,volume.ae_ne (upperTrace f z)] with w hw hv hw'
    rcases lt_or_gt_of_ne hw' with k|k
    · rw [W_one (hw.mpr k),sub_self,mul_zero,indicator_of_notMem
        (show w ∉ Ioi (upperTrace f z) from k.not_gt)]
    have hb : f (x,z,w) = true :=
      ((in_full_iff hf ha (lt_of_le_of_ne z.2.1 (Ne.symm hn)) w).mpr (hv k)).2 x hx
    rw [W_one hb,W_zero (mt hw.mp k.not_gt),sub_zero,one_mul,
      indicator_of_mem (show w ∈ Ioi (upperTrace f z) from k)]
    rfl
  · intro l
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (1:I)] with w hw
    have hm : f (x,z,w) ≠ true := fun ht => l.not_ge ((threshold_of_bit ha ht).trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne w.2.2 hw)))
    rw [W_zero hm,zero_mul]; rfl

theorem HighAt.missing (hy : HighAt f y)
    (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hx : 0 < x)
    {c : ℝ} (hc : ∀ᵐ z : I, lowerCut f < z → 1-(upperTrace f z:ℝ) ≤ c) :
    ((∫ z, D f x z)-outer f x y) ∈
      Icc (baseline f) (baseline f+c*((upperTrace f x:ℝ)-ZPlateau.q f)) := by
  let S := Iio (lowerCut f)
  let R := Ioo (lowerCut f) (upperTrace f x)
  let b := S.indicator (fun z => 1-(upperTrace f z:ℝ))
  let v := R.indicator (fun _ => c)
  have hb : Integrable b volume := (int_unit (ma ha) (a_box f)).indicator measurableSet_Iio
  have hv : Integrable v volume := (integrable_const _).indicator measurableSet_Ioo
  have he : (∫ z, b z) = baseline f := integral_indicator measurableSet_Iio
  have hr : (∫ z, v z) = c*((upperTrace f x:ℝ)-ZPlateau.q f) := by
    dsimp [v]
    rw [integral_indicator (show MeasurableSet R from measurableSet_Ioo),
      setIntegral_const,smul_eq_mul]
    dsimp [R]
    rw [massIoo (lowerCut_le_upperTrace _ hx),mul_comm]
    rfl
  have hp : ∀ᵐ z : I, missed f x y z ∈ Icc (b z) (b z+v z) := by
    filter_upwards [hy.miss_point hf ha h hx,hc,volume.ae_ne (lowerCut f),
      volume.ae_ne (upperTrace f x)] with z hz hc' hn hn'
    unfold b v
    rcases lt_or_gt_of_ne hn with l|l
    · rw [indicator_of_mem (show z ∈ S from l),indicator_of_notMem (show z ∉ R from
        fun he => l.not_ge he.1.le),hz.2.2.1 l,add_zero]
      exact ⟨le_rfl,le_rfl⟩
    rw [indicator_of_notMem (show z ∉ S from l.not_gt),zero_add]
    refine ⟨hz.1,?_⟩
    rcases lt_or_gt_of_ne hn' with u|u
    · rw [indicator_of_mem (show z ∈ R from ⟨l,u⟩)]
      exact hz.2.1.trans (hc' l)
    rw [indicator_of_notMem (show z ∉ R from fun he => u.not_ge he.2.le),hz.2.2.2 u]
  rw [miss_eq hf,← he,← hr,← integral_add hb hv]
  exact ⟨integral_mono_ae hb (miss_bd hf x y).int (hp.mono fun _ h => h.1),
    integral_mono_ae (miss_bd hf x y).int (hb.add hv) (hp.mono fun _ h => h.2)⟩

end Colouring.Continuum.Hessian
