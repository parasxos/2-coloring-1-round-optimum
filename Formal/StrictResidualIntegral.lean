module

public import StrictResidualLocal

@[expose] public section


/-! R09. Integrating the two pointwise prices and charging the exact area gives both corner bounds. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


include a b hl
lemma active_alpha (ha : area f=0) (hd : Large.gap g ≤ u g)
    (hs : 0 < trace g l-baseline f g (σ l)) : height g l < α g l := by
  have he := active_corner a b hl (by
    rw [ha]; exact mul_nonneg (sub_nonneg.mpr a.term.sel.orient) (sub_nonneg.mpr hd)) hs
  have hh : 0≤height g l := sub_nonneg.mpr hl.le
  have hu := upos a.term.sel
  have hp := (rows_cap g (core_le a hl)).trans_eq (height_id g l)
  have hα : 0≤α g l := sub_nonneg.mpr (rows_cap g (core_le a hl))
  obtain ⟨hb,hb'⟩ := beta_range a hl
  have hr : rows g l*max (β g l-height g l) 0 ≤ u g*β g l := by
    rcases le_total (β g l) (height g l) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact mul_nonneg hu.le hb
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h),
      mul_nonneg hh (sub_nonneg.mpr hb')]
  by_contra! h
  rw [Large.firstPrice,max_eq_right (sub_nonpos.mpr h),mul_zero,zero_mul,add_zero] at he
  linarith only [hs,he,mul_le_mul_of_nonneg_right hr hα]

lemma integrated (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hs : 0<trace g l-baseline f g (σ l)) {X : ℝ}
    (hx : X = firstPrice g l ∨ X = u g*max (α g l-height g l) 0) :
    trace g l-baseline f g (σ l) ≤ -u g*α g l*β g l+X*β g l+max (raw g l) 0*α g l := by
  have hα := lt_of_le_of_lt (show 0≤height g l from sub_nonneg.mpr hl.le)
    (active_alpha a b hl ha hd hs)
  have hβ : 0≤β g l := (beta_range a hl).1
  refine Large.corner (missing_nonneg a.flat.meas (core_le a hl)) (missing_bound a hl)
    hα.le hβ ?_ hs
  have hg := a.flat.meas
  let c := anchor g l-height g l*Large.gap g
  let I₀ := volume.restrict (J g l)
  have hn : Integrable (fun y => X/α g l*nA g l y) I₀ :=
    ((nA_bd hg l).int.const_mul _).integrableOn
  have hm : Integrable (fun y => (max (raw g l) 0/β g l-u g)*M g l y) I₀ :=
    ((M_bd hg l).int.const_mul _).integrableOn
  have hcn : Integrable (fun y => c+X/α g l*nA g l y) (volume.restrict (J g l)) :=
    (integrable_const _).add hn
  have hh : (∫ y in J g l, Large.total g l y+debit g l y) ≤ ∫ y in J g l,
      c+X/α g l*nA g l y+(max (raw g l) 0/β g l-u g)*M g l y :=
    setIntegral_mono_on_ae ((total_bd hg l).int.integrableOn.add
      (debit_bd hg l).int.integrableOn) (hcn.add hm) measurableSet_Ioo
      (both_faces a b hl ha hd hp hα hx)
  rw [integral_add (total_bd hg l).int.integrableOn (debit_bd hg l).int.integrableOn,
    integral_add hcn hm,integral_add (integrable_const _) hn,setIntegral_const,smul_eq_mul,
    massIoo (core_le a hl),integral_const_mul,integral_const_mul] at hh
  have hw : (∫ y in J g l, nA g l y) = dM g l := missing_col hg _
  have hw' : (∫ y in J g l, M g l y) = dM g l := rfl
  rw [hw,hw',show (σ l:ℝ)-lowerCut g = Strip.L g l from rfl] at hh
  rw [total_eq a.flat.meas,domain,split_interval (total_bd a.flat.meas l).int
    a.term.sel.orient (core_le a hl)]
  have he : baseline f g (σ l) =
      (Strip.L g l+Large.gap g)*anchor g l-height g l*(Large.gap g*Strip.L g l) := by
    unfold anchor Strip.L Large.gap height baseline
    rw [ha];ring
  rw [he]
  unfold c at hh
  linarith only [hh,band_price a b hl]

#print axioms integrated


end Colouring.Continuum.Residual
