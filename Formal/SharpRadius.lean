module

public import SharpCornerBound
public import SharpHinges
public import SharpEnvelope
public import TreeHighBound

@[expose] public section


/-! The two scalar envelope alternatives of alt-delta §2 on an actual
oriented onset. The low alternative includes control of both clipped
minima whenever the correction is nonnegative. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

theorem Onset.contact_envelopes (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hqt : lowerCut (flipOuter f) ≤ lowerCut f) :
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
    (middleMean s f ≤ h ∧ middleMean s (flipOuter f) ≤ c ∧
      T ≤ Sharp.lowBound K c h P Q A B ∧
      (0 ≤ T → max (middleMin s f) (middleMin s (flipOuter f)) ≤
        Sharp.minBound K c h P Q A B)) ∨
    ((h ≤ middleMean s f ∨ c ≤ middleMean s (flipOuter f)) ∧
      T ≤ Sharp.highBound K q t d P Q A B) := by
  obtain ⟨_,_,hq,ht,hsum,_⟩ := a.cuts
  obtain ⟨hA,hB,_⟩ := a.penalty_bounds
  obtain ⟨hi,ho⟩ := a.hinges
  rw [← hs] at hi ho
  have he : 2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f) =
      2*M (event f) - τ - (s:ℝ)*((lowerCut f:ℝ)*(1-(lowerCut f:ℝ))+
        (lowerCut (flipOuter f):ℝ)*(1-(lowerCut (flipOuter f):ℝ))-
        area f-area (flipOuter f)) := by rw [hi,ho]; ring
  have hk : 0 < 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + s := by
    linarith only [hsum,s.2.1]
  have hqt' : (lowerCut (flipOuter f):ℝ) ≤ lowerCut f := hqt
  have hc := sub_pos.mpr (hs.trans_lt hq)
  have hh := sub_pos.mpr (hs.trans_lt ht)
  have hr := a.two_corners hs
  dsimp only at hr ⊢
  rw [he] at hr
  rcases hr with ⟨hu,hv,hl⟩|⟨h,hh'⟩
  · have hP := add_nonneg (lowerCut (flipOuter f)).2.1 (div_nonneg hB hh.le)
    have hQ := add_nonneg (lowerCut f).2.1 (div_nonneg hA hc.le)
    have hp := (middle_bounds a.alt (s := s) (hs.trans_lt ht).le hsum).1
    have hb := (middle_bounds (flipOuter_alt a.alt) (s := s) (hs.trans_lt hq).le
      ((add_comm _ _).trans_lt hsum)).1
    obtain ⟨h₁,h₂⟩ := Sharp.low_bounds hk hh (sub_le_sub_right hqt' _) hA hB hP hQ hp hb
    refine Or.inl ⟨hu,hv,((div_le_iff₀' hk).mp hl).trans h₁,?_⟩
    exact fun h => h₂ ((div_nonneg h hk.le).trans hl)
  · exact Or.inr ⟨h,((div_le_iff₀' hk).mp hh').trans
      (Sharp.high_bounds hk s.2.1 (hs.trans_lt ht) hqt' hA hB)⟩

#print axioms Onset.contact_envelopes
end Colouring.Continuum
