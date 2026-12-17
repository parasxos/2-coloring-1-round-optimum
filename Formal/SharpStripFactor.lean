module

public import SharpStripExcess

@[expose] public section


/-! A07. A common factor applies before splitting the two sources
of excess. It can be bounded either by the nonfull-row indicator
or by the missing row length divided by the strip allowance. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y : I} {p : Blocks} {w₀ w₁ w : I → ℝ}

lemma ext_price {k W H E u a r v : ℝ} (ha : 0 < a) (hv : v ≤ r) (hr : r ≤ u+a)
    (hk : k∈Icc (0:ℝ) 1) (hw : W ≤ u+a) (hu : W ≤ u+H+E)
    (hh : 0 ≤ H) (he : 0 ≤ E) :
    k*(W-r) ≤ slope (u+a) u v*(u+a-r)+H*((u+a-r)/a)+E*min 1 ((u+a-r)/a) := by
  have hn := sub_nonneg.mpr hr
  have hp := mul_nonneg (slope_nonneg (u:=u) (hv.trans hr)) hn
  have ht := div_nonneg hn ha.le
  have hb : W-r ≤ slope (u+a) u v*(u+a-r)+H*((u+a-r)/a)+E*min 1 ((u+a-r)/a) := by
    rcases le_total r u with h|h
    · have h₀ : 1 ≤ (u+a-r)/a := (one_le_div ha).mpr (by linarith)
      rw [min_eq_left h₀]
      linarith only [hu,chord (le_add_of_nonneg_right ha.le) hv hr,mul_le_mul_of_nonneg_left h₀ hh]
    have h₀ : (u+a-r)/a ≤ 1 := (div_le_one ha).mpr (by linarith)
    rw [min_eq_right h₀]
    have hg : W-r ≤ (H+E)*((u+a-r)/a) := by
      rw [← mul_div_assoc,le_div_iff₀ ha]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw),
        mul_le_mul_of_nonneg_right hu hn]
    linarith only [hp,hg]
  exact (mul_le_mul_of_nonneg_left hb hk.1).trans (mul_le_of_le_one_left
    (add_nonneg (add_nonneg hp (mul_nonneg hh ht)) (mul_nonneg he (le_min zero_le_one ht))) hk.2)

lemma full_price {k W B E L r : ℝ} (hl : 0 < L) (hr : r ∈ Icc (0:ℝ) L)
    (hk : k∈Icc (0:ℝ) 1) (hw : W ≤ L) (hb : B ∈ Icc (0:ℝ) L)
    (he : 0 ≤ E) (hu : W=B+E) :
    k*(W-r) ≤ B*((L-r)/L)+E*(if r=L then (0:ℝ) else 1) := by
  split
  next hh =>
    rw [hh,sub_self,zero_div,mul_zero,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hk.1 (sub_nonpos.mpr hw)
  have hc : B-r ≤ B*((L-r)/L) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hb.2)]
  have hp := mul_nonneg hb.1 (div_nonneg (sub_nonneg.mpr hr.2) hl.le)
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hu,hc] : W-r ≤ B*((L-r)/L)+E) hk.1).trans
    (mul_le_of_le_one_left (add_nonneg hp he) hk.2)

def unpaid (g : Rule) (l : I) (y : I) := 1-(F g l).indicator (1:I→ℝ) y

lemma unpaid_bd (hg : Measurable g) (l : I) : Bounded (unpaid g l) :=
  Bounded.one.sub (Bounded.one.indicator (fullRows_meas (central_bd hg l) _ _))

lemma unpaid_eq (hy : y ∈ J g l) : unpaid g l y =
    if row (lowerCut g) (σ l) (centralTrace g l) y = L g l then (0:ℝ) else 1 := by
  split
  next he =>
    rw [unpaid,indicator_of_mem (show y∈F g l from ⟨hy,he⟩),Pi.one_apply,sub_self]
  next he => rw [unpaid,indicator_of_notMem (show y∉F g l from fun h => he h.2),sub_zero]

lemma unpaid_mass (hg : Measurable g) (hi : lowerCut g ≤ σ l) :
    (∫ y in J g l, unpaid g l y) = L g l - rows g l := by
  have hm := fullRows_meas (central_bd hg l) (lowerCut g) (σ l)
  unfold unpaid
  rw [integral_sub (integrable_const _) (Bounded.one.indicator hm).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,J,massIoo hi,integral_indicator_one hm,
    measureReal_def,Measure.restrict_apply hm,inter_eq_self_of_subset_left (show F g l ⊆ J g l
      from fun _ h => h.1)]
  rfl

def kVal (g : Rule) (l : I) (w : I → ℝ) (y z : I) := outgoingTrace g l (z,y)*
  (last g w z-row (lowerCut g) (σ l) (centralTrace g l) y)

lemma kVal_bd (hg : Measurable g) (hw : Bounded w) (l : I) :
    Bounded (Function.uncurry (kVal g l w)) :=
  ((outgoing_bd hg l).comp measurable_swap).mul (((last_bd g hw).comp measurable_snd).sub
    ((row_bd (central_bd hg l) _ _).comp measurable_fst))

lemma k_slice (hg : Measurable g) (ha : Alternating g) (hy : y ∈ J g l) (w : I → ℝ) :
    (∫ z in J g l, kVal g l w y z) = ∫ z in F g l, kVal g l w y z := by
  have hm := fullRows_meas (central_bd hg l) (lowerCut g) (σ l)
  have he : J g l ∩ F g l=F g l := inter_eq_self_of_subset_right (fun _ h => h.1)
  have hs : (∫ z in J g l, kVal g l w y z) = ∫ z in J g l, (F g l).indicator (kVal g l w y) z := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    by_cases h : z∈F g l
    · exact (indicator_of_mem h _).symm
    have hh : ¬outDeg g (z,y)≤l := fun h' => h (out_support ha hz hy.2 h')
    rw [indicator_of_notMem h]
    simp [kVal,outgoingTrace,hh]
  rw [hs,setIntegral_indicator hm,he]

#print axioms ext_price
#print axioms k_slice
end Colouring.Continuum.Strip
