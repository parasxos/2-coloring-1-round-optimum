module

public import TreeKernelMix
public import TreeEndpoints
public import SharpTradeTrace

@[expose] public section


/-! The two lower endpoints, and the sum of the two mixed kernels. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

variable {f : Rule} {s m x y : I}

lemma table_sections (ht : TradeTable f s m) :
    ∀ᵐ p : I×I, ∀ᵐ z : I, endpointPair f s m p.1 p.2 z := by
  have he := (show MeasurePreserving
    (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume from
      volume_preserving_prodAssoc).quasiMeasurePreserving.ae ht
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma outer_zero (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hx : ∀ᵐ p : I×I, f (x,p.1,p.2) = true ↔ p.1 < lowerTrace f p.2)
    (hy : y < 1) : outer f x y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hx,full_implies_zero hf h] with p hp hz
  by_cases hb : f (x,p.1,p.2) = true
  · have hs : f (p.1,p.2,y) ≠ true := fun he =>
      (sub_pos.mpr (show (y:ℝ) < 1 from hy)).not_ge
        ((outDeg_lower ha hy he).trans_eq (hz.1 (inDeg_one_of_lt ha (hp.mp hb))))
    rw [W_zero hs,mul_zero]; rfl
  rw [W_zero hb,zero_mul]; rfl

lemma degree_tail (hf : Measurable f) {r : I}
    (h : ∀ᵐ z, f (x,y,z) = true ↔ r < z) : D f x y = 1-(r:ℝ) := by
  have he : ∀ᵐ z, W f x y z = (Ioi r).indicator (1 : I→ℝ) z := by
    filter_upwards [h] with z hz
    by_cases hr : r < z
    · rw [W_one (hz.mpr hr),indicator_of_mem (show z ∈ Ioi r from hr)]; rfl
    rw [W_zero (mt hz.mp hr),indicator_of_notMem (show z ∉ Ioi r from hr)]
  rw [← D_integral hf,integral_congr_ae he,integral_indicator_one measurableSet_Ioi,
    measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)]

lemma charge_zero (ha : Alternating f) (hy : upperTrace f y = lowerCut f)
    (hx : ∀ᵐ z, f (x,y,z) = true ↔ lowerCut f < z) : charge f x y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with z hz
  by_cases hb : f (x,y,z) = true
  · have hh : D f y z = 0 := after_zero_above ha (hy.trans_lt (hz.mp hb)) 0
    rw [hh,mul_zero]; rfl
  rw [W_zero hb,zero_mul]; rfl

lemma low_pair_F (hi : Initial f s) (ht : TradeTable f s m) :
    ∀ᵐ p : I×I, p.1 < s → p.2 < s → F₂ f p.1 p.2 = 1-q f*t f := by
  let a := hi.sel
  have hl := hi.bitL
  rw [Measure.volume_eq_prod] at hl
  filter_upwards [table_sections ht,Measure.quasiMeasurePreserving_fst.ae
    (Measure.ae_ae_of_ae_prod hl),Measure.quasiMeasurePreserving_fst.ae hi.flat,
    Measure.quasiMeasurePreserving_snd.ae hi.flat] with p hp hx hx' hy'
  intro l r
  have he := hp.mono fun z hz => hz.1 l r
  have hD := he.mono fun _ hz => hz.1
  have hN : ∀ᵐ z, flipOuter f (p.2,p.1,z) = true ↔ lowerCut (flipOuter f) < z :=
    he.mono fun _ hz => hz.2.1
  have hn : N f p.1 p.2 = 1-t f := degree_tail (flipOuter_meas a.meas) hN
  have hz : Z f p.1 p.2 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he] with z hz
    rw [W_zero hz.2.2,zero_mul]; rfl
  rw [F₂,K,degree_tail a.meas hD,hn,hz,
    outer_zero a.meas a.alt a.min (hx.mono fun _ hh => hh l) (r.trans_le s.2.2),
    charge_zero a.alt (hy' r).1 hD,
    charge_zero (flipOuter_alt a.alt) (hx' l).2 hN]
  unfold q
  ring

lemma HighAt.mix_low (hy : HighAt f y) (hy' : HighAt (flipOuter f) y)
    (hi : Initial f s) (ht : t f < q f) :
    ∀ᵐ x : I, x < s → F₂ f x y + F₂ f y x + 2*m₁ f x = 4+KI f := by
  let a := hi.sel
  have hf := flipOuter_meas a.meas
  have ha := flipOuter_alt a.alt
  have h := flipOuter_minimal a.meas a.min
  filter_upwards [hi.flat,hy.combo hy' a.meas a.alt a.min,volume.ae_ne (0:I)]
    with x hx he hn
  intro l
  obtain ⟨hl,hr⟩ := hx l
  have hxy := l.trans_le hi.low
  have hxq : x < lowerCut f := hxy.trans ht
  have hp : (0:I) < x := lt_of_le_of_ne x.2.1 (Ne.symm hn)
  have h₁ := hy.missing a.meas a.alt a.min hp (c:=1)
    (Eventually.of_forall fun z _ => sub_le_self _ (upperTrace f z).2.1)
  have h₂ := hy'.missing hf ha h hp (c:=1)
    (Eventually.of_forall fun z _ => sub_le_self _ (upperTrace (flipOuter f) z).2.1)
  rw [hl,q,sub_self,mul_zero,add_zero] at h₁
  rw [hr,q,sub_self,mul_zero,add_zero] at h₂
  rw [he hxq hxy (by rw [hl]; exact upper_cut_ge a.meas a.alt a.min)
    (by rw [hr]; exact upper_cut_ge hf ha h),le_antisymm h₁.2 h₁.1,le_antisymm h₂.2 h₂.1,
    KI,lower_trace_mass a.meas a.alt a.min,lower_trace_mass hf ha h,add_assoc]
  rfl

end Colouring.Continuum.Hessian
