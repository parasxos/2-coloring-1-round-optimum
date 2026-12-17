module

public import StrictLowRow
public import SharpHessian
public import TreeKernelMix

@[expose] public section


/-! No endpoint limit is needed in the low square. The actual
two-position kernel depends on the first marked rank only. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian.Low
open ZPlateau
open Collapse (Bounded bbits byOut)
variable {f : Rule} {s m : I} (h : Low f s m)
include h

lemma actual : ∀ᵐ p : P, p.1 < s → p.2 < s → ∀ᵐ z : I,
    W f p.1 p.2 z * ((upperTrace (flipOuter f) p.1:ℝ) - D f p.2 z) =
    (Iio (lowerCut f)).indicator
      (fun z => max ((upperTrace (flipOuter f) p.1:ℝ) + upperTrace f z - 1) 0) z +
    (Iio (lowerCut f))ᶜ.indicator (fun _ => (upperTrace (flipOuter f) p.1:ℝ)) z := by
  have he := spectator h.term.sel.meas h.term.sel.alt h.term.sel.min
  filter_upwards [after_response h.term.sel.min h.term.sel.meas,
    measurePreserving_fst.quasiMeasurePreserving.ae
      (h.incoming.and (h.bound.and (volume.ae_ne (0:I)))),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (h.outgoing.and (he.and (h.flat.and (volume.ae_ne (0:I)))))] with p hr hx hy
  intro l r
  let v := (upperTrace (flipOuter f) p.1:ℝ)
  have hy₀ : 0 < p.2 := lt_of_le_of_ne p.2.2.1 hy.2.2.2.symm
  have hh : N f p.1 p.2 = 1-v := (hx.1 l _ hy₀ r).1
  filter_upwards [hr,hy.1 r hy₀,volume.ae_ne (lowerCut f)] with z hz ht hn
  have h₀ : f (p.1,p.2,z) = true ↔ D f p.2 z < v := by
    change (f (p.1,p.2,z) = true ↔ N f p.1 p.2 + D f p.2 z < 1) at hz
    rw [hz,hh]
    constructor <;> intro he <;> linarith only [he]
  rcases hn.lt_or_gt with hl|hl
  · have hm : z ∈ Iio (lowerCut f) := hl
    rw [indicator_of_mem hm,indicator_of_notMem (notMem_compl_iff.mpr hm),add_zero]
    have h₁ := hx.2.1 l
    change v ≤ 1 - upperCut f at h₁
    by_cases hw : f (p.1,p.2,z) = true
    · have hD := h₀.mp hw
      have ha : upperCut f < (upperTrace f z:ℝ) := by linarith only [h₁,hD,(ht hl).1]
      rw [W_true hw,one_mul,(ht hl).2 ha]
      change v - _ = max (v + _ - 1) 0
      rw [max_eq_left (by linarith only [hD,(ht hl).1] : 0 ≤ v+(upperTrace f z:ℝ)-1)]
      ring
    rw [W_false hw,zero_mul]
    symm
    apply max_eq_right
    change v + (upperTrace f z:ℝ) - 1 ≤ 0
    by_cases ha : upperCut f < (upperTrace f z:ℝ)
    · linarith only [(ht hl).2 ha,le_of_not_gt (mt h₀.mpr hw)]
    linarith only [le_of_not_gt ha,h₁]
  have hm : z ∉ Iio (lowerCut f) := hl.not_gt
  rw [indicator_of_notMem hm,indicator_of_mem (mem_compl hm),zero_add]
  have hy' := hy.2.2.1 r
  have hs : upperTrace f p.2 < z := hy'.trans_lt hl
  have hw := (hy.2.1 (r.trans h.tsmall) _ (lt_of_le_of_ne p.1.2.1 hx.2.2.symm)).1 _ hs
  have hD : D f p.2 z = 0 := after_zero_above h.term.sel.alt hs 0
  rw [W_true hw,hD,sub_zero,one_mul]

lemma kernel_eq : ∀ᵐ p : P, p.1 < s → p.2 < s → F₂ f p.1 p.2 = rowKernel f p.1 := by
  filter_upwards [h.actual,h.other_zero,measurePreserving_fst.quasiMeasurePreserving.ae h.incoming,
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I))] with p ha hz hi hn
  intro l r
  obtain ⟨hl,hr⟩ := hz l r
  obtain ⟨hv,he⟩ := hi l _ (lt_of_le_of_ne p.2.2.1 hn.symm) r
  let v := (upperTrace (flipOuter f) p.1:ℝ)
  let A := Iio (lowerCut f)
  let g := fun z => max (v + (upperTrace f z:ℝ) - 1) 0
  have h₁ : Bounded (fun z => W f p.1 p.2 z) := (bbits h.term.sel.meas).comp (by fun_prop)
  have h₂ : Bounded (fun z => D f p.2 z) := (byOut h.term.sel.meas).comp (by fun_prop)
  have h₃ : Bounded g := (cost_bounded h.term.sel.alt).comp
    (measurable_const (a:=p.1) |>.prodMk measurable_id)
  have ma : MeasurableSet A := measurableSet_Iio
  have eq : D f p.1 p.2*v - charge f p.1 p.2 = rowCost f p.1 + (1-q f)*v := by
    have e : (∫ z, W f p.1 p.2 z) = D f p.1 p.2 := Collapse.int_out h.term.sel.meas p
    have eh : (∫ _ in Aᶜ, v) = (1-q f)*v := by
      rw [setIntegral_const,smul_eq_mul,measureReal_compl ma,probReal_univ,massIio]
      rfl
    change _ = (∫ z in A, g z) + _
    rw [← e,← integral_mul_const,charge,← integral_sub (h₁.int.mul_const v) (h₁.mul h₂).int,
      ← eh,← integral_indicator ma,← integral_indicator ma.compl,
      ← integral_add (h₃.int.indicator ma) ((integrable_const v).indicator ma.compl)]
    apply integral_congr_ae
    filter_upwards [ha l r] with z hh
    rw [← mul_sub]
    exact hh
  unfold F₂ K rowKernel
  rw [hl,hr,hv,he]
  unfold v at eq
  linarith only [eq]

theorem vanish : ∀ᵐ x, x < s → V f x = 0 := by
  have a := h.term.sel
  apply low_flat h h.mixed (rowKernel_bd a.alt).int h.kernel_eq (D:=1-q f*t f)
  filter_upwards [h.dualCap,volume.ae_ne (0:I)] with x he hn
  intro l
  have hh := rowCost_le a.meas a.alt a.min (upos a) h.cap
    (lt_of_le_of_ne x.2.1 hn.symm) (he (l.trans_le h.le_cut))
  unfold V at hh
  unfold rowKernel V
  exact ⟨by linarith only [rowCost_pos f x],by linarith only [hh]⟩

#print axioms vanish
end Colouring.Continuum.Hessian.Low
