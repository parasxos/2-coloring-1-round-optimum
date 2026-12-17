module

public import SharpRefinedPrice
public import SharpRefinedScalar
public import SharpRadius
public import TreeFinalSquare

@[expose] public section


/-! The sharper low corner (alt-contact §2, equation (5)).
Once the high estimate is negative, the gap bound on the clipped
minima is furnished by the ordinary low corner. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring

def Sharp.refinedBound (K D h A B P Q a m : ℝ) :=
  let F := (K*D-A+B)/K
  let C := max P Q/(h*K)
  let C' := (max P Q+m)/(h*K)
  let r := a+B
  F^2/4+|F| *C'*r/2+((C')^2/3+C^2/4)*r^2

namespace Continuum

open Colouring.Tree

variable {f : Rule} {s : I} {τ m : ℝ}

theorem Onset.refined_bound (o : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hu : middleMean s f ≤ (lowerCut (flipOuter f):ℝ)-s)
    (hm : max (middleMin s f) (middleMin s (flipOuter f)) ≤ m) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := (s:ℝ)
    let K := 1-q-t+d
    let c := q-d
    let h := t-d
    let A := area f
    let B := area (flipOuter f)
    let P := t+B/h
    let Q := q+A/c
    let T := 2*M (event f) - τ - d*(q*(1-q)+t*(1-t)-A-B)
    m+Q*B/(h*K) ≤ h →
    T/K ≤ Sharp.refinedBound K (q-t) h A B P Q (commonArea f) m := by
  intro q t d K c h A B P Q T hgap
  obtain ⟨_,_,hq,ht,hsum,_⟩ := o.cuts
  obtain ⟨hA,hB,_⟩ := o.penalty_bounds
  have ha : 0 ≤ commonArea f := setIntegral_nonneg measurableSet_Iio fun y _ => o.widths.1 y
  have hk : 0 < K := by unfold K q t d; linarith only [hsum,s.2.1]
  have hc : 0 < c := sub_pos.mpr (hs.trans_lt hq)
  have hh : 0 < h := sub_pos.mpr (hs.trans_lt ht)
  have hP : 0 ≤ P := add_nonneg (lowerCut (flipOuter f)).2.1 (div_nonneg hB hh.le)
  have hQ : 0 ≤ Q := add_nonneg (lowerCut f).2.1 (div_nonneg hA hc.le)
  have hpm := (le_max_left _ _).trans hm
  have hbm := (le_max_right _ _).trans hm
  have hbm' := hbm.trans ((le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hQ hB) (mul_pos hh hk).le)).trans hgap)
  have hβ := (add_le_add_left hbm (Q*B/(h*K))).trans hgap
  have hv := middle_bounds o.alt (s := s) (hs.trans_lt ht).le hsum
  have hp := hv.1
  have hb := (middle_bounds (flipOuter_alt o.alt) (s := s) (hs.trans_lt hq).le
    ((add_comm _ _).trans_lt hsum)).1
  obtain ⟨hi,ho⟩ := o.hinges
  rw [← hs] at hi ho
  have he : 2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f) = T := by
    unfold T A B q t d
    rw [hi,ho]
    ring
  have ht' := o.refined_price hs hbm'
  rw [he] at ht'
  obtain ⟨hl,hr⟩ := o.refined_charge hs
  have hD : q-t = c-h := by unfold c h; ring
  change _ ≤ Sharp.refinedBound K (q-t) h A B P Q (commonArea f) m
  rw [hD]
  have hd : (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) = c-h := hD
  rw [hd] at hl
  have hz := Sharp.refined_reduction (c := c) hk hh (hp.trans hv.2.1) hu hp hb ha hB
    hP hQ hpm hbm hβ hl hr ht'
  exact hz.trans (Sharp.final_square hp hb (add_nonneg ha hB)
    (div_nonneg (add_nonneg (hP.trans (le_max_left _ _)) (hp.trans hpm)) (mul_pos hh hk).le))

theorem Onset.refined_of_high_neg (o : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := (s:ℝ)
    let K := 1-q-t+d
    let c := q-d
    let h := t-d
    let A := area f
    let B := area (flipOuter f)
    let P := t+B/h
    let Q := q+A/c
    let T := 2*M (event f) - τ - d*(q*(1-q)+t*(1-t)-A-B)
    let m₀ := Sharp.minBound K c h P Q A B
    0 ≤ T → Sharp.highBound K q t d P Q A B < 0 → m₀+Q*B/(h*K) ≤ h →
      T ≤ Sharp.lowBound K c h P Q A B ∧
      T/K ≤ Sharp.refinedBound K (q-t) h A B P Q (commonArea f) m₀ := by
  intro q t d K c h A B P Q T m₀ hT hh hgap
  rcases o.contact_envelopes hs o.orient with ⟨hu,_,ht,hm⟩|⟨_,ht⟩
  · exact ⟨ht,o.refined_bound hs hu (hm hT) hgap⟩
  · exact (hh.not_ge (hT.trans ht)).elim

#print axioms Onset.refined_of_high_neg
end Continuum
end Colouring
