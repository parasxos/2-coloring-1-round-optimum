module

public import StrictCutCompare
public import SharpKernelSquare
public import TreeBinary

@[expose] public section


/-! A04. Larger-cut comparison with the full deficit on the complementary
high child. The proof uses the low rectangle sign, not an empty top. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule}

lemma larger_overlap (h : Selected f) :
    P₂ f (lowerCut f) ≤ area f*(area (flipOuter f)+(1-q f)*(q f-t f)) := by
  let L := lowerCut (flipOuter f)
  let R := lowerCut f
  have hw : traceStrip (flipOuter f) R ⊆ traceStrip (flipOuter f) L ∪ (Ioc L R ×ˢ Ioi R) := by
    intro p hp
    by_cases hc : p.1 ≤ L
    · exact Or.inl ⟨hc,lt_of_le_of_lt h.orient hp.2.1,hp.2.2⟩
    exact Or.inr ⟨⟨lt_of_not_ge hc,hp.1⟩,hp.2.1⟩
  have hv := (measureReal_mono (μ:=volume) hw).trans (measureReal_union_le _ _)
  rw [show volume.real (Ioc L R ×ˢ Ioi R) = volume.real (Ioc L R)*volume.real (Ioi R)
      from measureReal_prod_prod _ _,Tree.len h.orient,
    measureReal_def volume (Ioi R),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr R.2.2),
    show volume.real (traceStrip (flipOuter f) L) = area (flipOuter f) from
      strip_area (flipOuter_meas h.meas) (flipOuter_alt h.alt)
        (flipOuter_minimal h.meas h.min),mul_comm] at hv
  have hp := P₂_product h.alt (lowerCut f)
  rw [strip_area h.meas h.alt h.min] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hv (area_nonneg h.meas h.alt h.min))

lemma larger_occupied (h : Selected f) :
    occupancy f (lowerCut f) ≤ (t f*area f+q f*area (flipOuter f))/u f := by
  rw [le_div_iff₀ (upos h),mul_comm,← widthSum_eq h.meas h.alt,occupancy,← integral_const_mul]
  refine setIntegral_mono_on_ae ((cost_int h.meas _).const_mul _).integrableOn
    (widthSum_int h.meas h.alt).integrableOn (lowRect_meas f) ?_
  filter_upwards [low_sign h.meas h.alt h.response,
    Measure.quasiMeasurePreserving_snd.ae (width_range h.meas h.alt h.min),
    Measure.quasiMeasurePreserving_fst.ae (width_range (flipOuter_meas h.meas)
      (flipOuter_alt h.alt) (flipOuter_minimal h.meas h.min))] with p hs hq ht hp
  by_cases he : p ∈ occupied f (lowerCut f)
  · rw [indicatorCost,indicator_of_mem he,Pi.one_apply,mul_one,widthSum,width,width,u,t,q,q]
    have hh : wL f p.2+wL (flipOuter f) p.1 < 1 := hs.mp he.2
    linarith only [hh]
  rw [indicatorCost,indicator_of_notMem he,mul_zero]
  exact add_nonneg (hq hp.2).1 (ht hp.1).1

lemma larger_loss (h : Selected f) (ht : 0.365 < t f) (hq : q f < 0.375) :
    Child.highLoss f (lowerCut f) (1-2*q f) ≤ loss f (lowerCut f) := by
  have ht' : t f ≤ q f := h.orient
  have he := Tree.envelope_feasible (k:=1-2*q f) (by linarith) (by linarith)
  obtain ⟨_,_,_,hl,_⟩ := attainment
  exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr (hl.csInf_eq.le.trans (hl.2 he)))
    (by norm_num))

lemma larger_cut (h : Selected f) (ht : 0.365 < t f) (hq : q f < 0.375)
    (ho : overflow f = 0) :
    let A := area f
    let B := area (flipOuter f)
    let d := q f-t f
    Child.highLoss f (lowerCut f) (1-2*q f) ≤
      A*B+A*(B+(1-q f)*d)+q f*(A*B/u f+d*((t f*A+q f*B)/u f))+
        (q f)^2*d^2+d*A*B/t f := by
  dsimp only
  have hp : 2*(lowerCut f:ℝ) ≤ 1 := by change 2*q f ≤ 1; linarith only [hq]
  have hw := compare h h.orient le_rfl hp
  dsimp only at hw
  have hz : gone f (lowerCut f) = 0 := by rw [gone_integral h le_rfl]; simp
  have he : kept f (lowerCut f) = area f := (sub_eq_zero.mp hz).symm
  have ha := ordinary h hp h.orient
  dsimp only at ha
  have hm : max (1-(lowerCut f:ℝ)-t f) (t f) = t f := max_eq_right (by
    change 1-q f-t f ≤ t f
    linarith only [ht,show t f ≤ q f from h.orient])
  rw [hm,strip_area h.meas h.alt h.min,sub_self,zero_add] at ha
  have hb : penalty f 1 ≤ area f*area (flipOuter f)/u f := by
    have hh := clipped_product h
    rw [ho,mul_zero,sub_zero,sub_zero,sub_zero] at hh
    rwa [le_div_iff₀ (upos h),mul_comm]
  have hc := (cubic_bound h le_rfl).trans
    (mul_le_mul_of_nonneg_left (larger_occupied h) (lowerCut f).2.1)
  have hg : 0 ≤ ∫ x in Ioc (lowerCut (flipOuter f)) (lowerCut f), surplus f 1 (lowerCut f) x :=
    integral_nonneg fun _ => integral_nonneg fun _ => le_max_right _ _
  have hd : 0 ≤ q f-t f := sub_nonneg.mpr h.orient
  rw [he,hz] at hw
  have hj := mul_le_mul_of_nonneg_left (sub_le_self _ hg |>.trans (add_le_add hc ha)) hd
  rw [show (lowerCut f:ℝ) = q f from rfl] at hw hj
  apply (larger_loss h ht hq).trans
  simp only [div_eq_mul_inv] at hw hj hb ⊢
  linarith only [hw,hj,larger_overlap h,mul_le_mul_of_nonneg_left hb (qpos h).le]

#print axioms larger_cut
end Colouring.Continuum.Intermediate
