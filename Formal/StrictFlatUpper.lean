module

public import StrictFlatActive

@[expose] public section


/-! A14. Charge the omitted incoming set at its own price above the larger cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


private lemma high_charge (hh : Measurable h) (he : IncomingTest 1 h (x,y))
    (ht : t g≤1-N h x y)
    (hc : ∀ᵐ z:I, N h z x ≤ 1-t g ∧ (lowerCut g<z → N h z x ≤ N h x y)) :
    Hessian.charge h x y ≤ q g*(D h x y-t g)+(1-N h x y-q g)*(D h x y-(1-N h x y)) := by
  let B := fun i => W h i x y
  let R := fun i => N h i x
  let n := N h x y
  let A := (Iio (lowerCut g)).indicator (fun _ => 1-n-t g)
  have hb : Bounded B := (Collapse.bbits hh).comp (show Measurable (fun i:I=>(i,x,y)) by fun_prop)
  have hr : Bounded R := (N_bd hh).comp (show Measurable (fun i:I=>(i,x)) by fun_prop)
  have ha : Integrable A volume := (integrable_const _).indicator measurableSet_Iio
  have hw : (∫ i, R i-B i*R i) ≤ ∫ i, (n-B i*n)+A i := by
    refine integral_mono_ae (hr.sub (hb.mul hr)).int
      (((integrable_const _).sub (hb.int.mul_const _)).add ha) ?_
    filter_upwards [hc,volume.ae_ne (lowerCut g)] with i hi hn
    have hu : B i ≤ 1 := (bits_bounds _ _).2
    have hl : 0 ≤ B i := (bits_bounds _ _).1
    unfold A
    rcases lt_or_gt_of_ne hn with h|h
    · rw [indicator_of_mem (show i∈Iio (lowerCut g) from h)]
      have hv : R i ≤ 1-t g := hi.1
      have ht' : t g ≤ 1-n := ht
      linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu),
        mul_nonneg hl (sub_nonneg.mpr ht')]
    rw [indicator_of_notMem (show i∉Iio (lowerCut g) from h.not_gt)]
    have hv : R i ≤ n := hi.2 h
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  have he' : (∫ i, A i) = q g*(1-n-t g) := by
    unfold A
    rw [integral_indicator measurableSet_Iio,setIntegral_const,massIio,smul_eq_mul];rfl
  erw [integral_sub hr.int (hb.mul hr).int,
    integral_add ((integrable_const n).sub (hb.int.mul_const n)) ha,he',
    integral_sub (integrable_const _) (hb.int.mul_const _),integral_mul_const,integral_const,
    probReal_univ,one_smul,show (∫ i,B i) = n from N_integral hh x y] at hw
  change 1-(∫ i, R i) ≤ 1*(n+D h x y)-n*D h x y-
    (∫ i,B i*R i)-Hessian.charge h x y at he
  unfold n at he hw
  linarith only [he,hw]

include a b c
theorem active_upper :
    ∀ᵐ v:Pair, v∈Removal.traceStrip g (lowerCut g) →
      Hessian.charge h v.1 v.2 ≤ q g*(D g v.1 v.2-t g)+max (D g v.1 v.2-q g) 0 ^ 2/4 := by
  have ho : Optimal (2-2*(1:ℝ)) h := by norm_num;exact c.opt
  filter_upwards [active_caps a b c,active_degree a b,c.toSpikeReset.sections,
    incoming_of_ordered c.meas ho] with v hv hv' hs he hu
  obtain ⟨hx,hy⟩ := hv' hu
  obtain ⟨_,_,hd⟩ := hs hx.1 hx.2 hu.2.1
  have hD : D h v.1 v.2 = D g v.1 v.2 := congrArg Subtype.val hd
  have hc := hv hx hu.2.1
  rcases le_total (1-N h v.1 v.2) (q g) with hq|hq
  · have hh : Hessian.charge h v.1 v.2 ≤ (1-N h v.1 v.2)*(D h v.1 v.2-t g) :=
      incoming_charge (r:=lowerCut (flipOuter g)) c.meas he (hc.mono fun _ h => h.1)
    rw [hD] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hy.le))).trans
      (le_add_of_nonneg_right (by positivity))
  have hh := high_charge c.meas he ((show t g≤q g from a.term.sel.orient).trans hq) hc
  rw [hD] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have hm := mul_le_mul_of_nonneg_left (le_max_left (D g v.1 v.2-q g) 0) (sub_nonneg.mpr hq)
  linarith only [hm,sq_nonneg (2*(1-N h v.1 v.2-q g)-max (D g v.1 v.2-q g) 0)]

#print axioms active_upper

end Colouring.Continuum.OneFlat
