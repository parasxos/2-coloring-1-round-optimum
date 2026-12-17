module

public import SharpMatchFlat

@[expose] public section


/-! K01. Recover the order of the actual cuts and the full zero interval
from the flat interval common to both orientations. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def JointFlat (k:Rule) := ∀ᵐ x:I,x<lowerCut k → x<lowerCut (flipOuter k) →
    WeightedLayer.rise k x=0 ∧ WeightedLayer.rise (flipOuter k) x=0

lemma total_flat (h:∀ᵐ x:I,x<lowerCut f → WeightedLayer.rise f x=0) :
    WeightedLayer.total f = 0 := by
  apply integral_eq_zero_of_ae
  exact (ae_restrict_iff' measurableSet_Iio).mpr h

lemma total_cap {s A:ℝ} {w:I} (ha:Alternating f) (hw:w≤lowerCut f)
    (hx:∀ᵐ x:I,x<w → WeightedLayer.rise f x=0)
    (hh:∀ᵐ x:I,x<lowerCut f → s*WeightedLayer.rise f x≤A) :
    s*WeightedLayer.total f ≤ (q f-w)*A := by
  have he : Iio (lowerCut f)=Iio w∪Ico w (lowerCut f) := by
    ext x
    simp only [mem_union,mem_Iio,mem_Ico]
    grind
  have hi:= (rise_int ha).const_mul s
  rw [WeightedLayer.total,←integral_const_mul,he,setIntegral_union
    (show Disjoint (Iio w) (Ico w (lowerCut f)) from disjoint_left.mpr fun _ h h'=>not_lt.mpr h'.1 h) measurableSet_Ico hi.integrableOn hi.integrableOn]
  have hz : (∫ x in Iio w,s*WeightedLayer.rise f x)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hx] with x hh hy
    exact (congrArg (s*·) (hh hy)).trans (mul_zero s)
  rw [hz,zero_add]
  have hu : (∫ _ in Ico w (lowerCut f),A)=(q f-w)*A := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hw)]
    rfl
  rw [←hu]
  apply setIntegral_mono_on_ae hi.integrableOn (integrable_const _) measurableSet_Ico
  filter_upwards [hh] with x he h
  exact he h.2

include a b c
theorem match_order (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hx:JointFlat (residual g l)) :
    t (residual g l)<q (residual g l) := by
  have w:=forward_scale a b c hp hr
  have v:=parameters a b c
  by_contra! h
  have hl:lowerCut (residual g l)≤lowerCut (flipOuter (residual g l)):=h
  have h₀:=total_flat (f:=residual g l) (hx.mono fun _ he hu=>(he hu (hu.trans_le hl)).1)
  have hc:=total_cap (flipOuter_alt (transport_at a b c hp hr).alt) hl
    (hx.mono fun _ he hu=>(he hu (hu.trans_le hl)).2) (raw_low a b c hr).2
  apply v.match_reverse
  · rw [←w.area,h₀,mul_zero]
  · linarith only [mul_le_mul_of_nonneg_left h w.dp.le,w.left,w.right]
  rw [←w.dual,pow_two,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc w.dp.le).trans_eq ?_
  rw [←mul_assoc]
  congr 1
  · change dil g l*(t (residual g l)-q (residual g l))=_
    linarith only [w.left,w.right]
  unfold K
  ring

theorem match_inputs (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hx:JointFlat (residual g l)) :
    costB g l=0 ∧ 1.8*z g<rightWidth g l+z g-leftWidth g l ∧
    ∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) →
      WeightedLayer.rise (residual g l) x=0 ∧ WeightedLayer.rise (flipOuter (residual g l)) x=0 := by
  have hl:lowerCut (flipOuter (residual g l))<lowerCut (residual g l):=match_order a b c hp hr hx
  have he:=hx.mono fun _ h => fun ht => h (lt_trans ht hl) ht
  have hb:costB g l=0 := by
    rw [←(forward_scale a b c hp hr).dual,total_flat (he.mono fun _ h ht=>(h ht).2),mul_zero]
  exact ⟨hb,(parameters a b c).match_gap hb,he⟩

#print axioms match_order
#print axioms match_inputs
end Colouring.Continuum.Residual.Arms.Swap
