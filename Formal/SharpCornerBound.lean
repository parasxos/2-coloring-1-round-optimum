module

public import SharpPrice
public import TreeMiddleCharge
public import TreeAreaBounds
public import SharpOrdered
public import SharpCorners

@[expose] public section


/-! C13. The upper correction for an actual contact is bounded by one of
the two scalar corners. The middle means and both exterior caps here are
taken from that contact. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

private theorem normal_charge {K c h P p U A cost : ℝ} (hk : 0 < K) (hc : 0 < c)
    (hP : 0 ≤ P)
    (he : c*K*U - min (c*K*(U-p)+p*A) (P*A) + K*max ((K+P)*U-P*(K+h)) 0 ≤ cost) :
    let X := A/(c*K)
    let U₀ := P*(K+h)/(K+P)
    K*(c*U - min (c*(U-p)+p*c*X) (c*P*X) + (K+P)*max (U-U₀) 0) ≤ cost := by
  have hkp : 0 < K+P := by positivity
  have h₁ : K*(c*(U-p)+p*c*(A/(c*K))) = c*K*(U-p)+p*A := by field_simp
  have h₂ : K*(c*P*(A/(c*K))) = P*A := by field_simp
  have h₃ : (K+P)*max (U-P*(K+h)/(K+P)) 0 = max ((K+P)*U-P*(K+h)) 0 := by
    rw [mul_max_of_nonneg _ _ hkp.le,mul_zero,mul_sub,mul_div_cancel₀ _ hkp.ne']
  dsimp only
  rw [h₃,mul_add K,mul_sub K,mul_min_of_nonneg _ _ hk.le,h₁,h₂]
  linarith only [he]

private theorem corner_reduce {K c h P Q A B p b U V T L R : ℝ}
    (hk : 0 < K) (hc : 0 < c) (hh : 0 < h) (hP : h ≤ P) (hQ : c ≤ Q)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : 0 ≤ p ∧ p ≤ U ∧ U ≤ K+h) (hv : 0 ≤ b ∧ b ≤ V ∧ V ≤ K+c)
    (hl : c*K*U - min (c*K*(U-p)+p*A) (P*A) + K*max ((K+P)*U-P*(K+h)) 0 ≤ L)
    (hr : h*K*V - min (h*K*(V-b)+b*B) (Q*B) + K*max ((K+Q)*V-Q*(K+c)) 0 ≤ R)
    (ht : T ≤ K*(U*V+p*(h-p)+b*(c-b))-L-R) :
    let X := A/(c*K)
    let Y := B/(h*K)
    let U₀ := P*(K+h)/(K+P)
    let V₀ := Q*(K+c)/(K+Q)
    (U ≤ h ∧ V ≤ c ∧ T/K ≤ Sharp.lowCorner c h P Q X Y p b) ∨
    ((h ≤ U ∨ c ≤ V) ∧ T/K ≤ Sharp.highCorner c h P Q X Y U₀ V₀) := by
  have hP' := hh.le.trans hP
  have hQ' := hc.le.trans hQ
  have hL := normal_charge hk hc hP' hl
  have hR := normal_charge hk hh hQ' hr
  let X := A/(c*K)
  let Y := B/(h*K)
  let U₀ := P*(K+h)/(K+P)
  let V₀ := Q*(K+c)/(K+Q)
  have score : T/K ≤ Sharp.cornerScore K c h P Q X Y p b U V U₀ V₀ := by
    rw [div_le_iff₀ hk]
    dsimp only [Sharp.cornerScore,X,Y,U₀,V₀] at hL hR ⊢
    linarith only [hL,hR,ht]
  have hU₀ : h ≤ U₀ := by
    unfold U₀; rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hk hP')]
    linarith only [mul_le_mul_of_nonneg_left hP hk.le]
  have hV₀ : c ≤ V₀ := by
    unfold V₀; rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hk hQ')]
    linarith only [mul_le_mul_of_nonneg_left hQ hk.le]
  have hx : 0 ≤ X := div_nonneg hA (mul_pos hc hk).le
  have hy : 0 ≤ Y := div_nonneg hB (mul_pos hh hk).le
  rcases Sharp.two_corners hk.le hc.le hh.le hP' hQ' hx hy hu.1 hv.1
      (hu.1.trans hu.2.1) (hv.1.trans hv.2.1) hu.2.2 hv.2.2 hU₀ hV₀ with
    ⟨hl,hr,he⟩|⟨hh,he⟩
  · exact Or.inl ⟨hl,hr,score.trans he⟩
  · exact Or.inr ⟨hh,score.trans he⟩

variable {f : Rule} {s : I} {τ : ℝ}

theorem Onset.two_corners (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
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
    let p := middleMin s f
    let b := middleMin s (flipOuter f)
    let U := middleMean s f
    let V := middleMean s (flipOuter f)
    let T := 2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f)
    let X := A/(c*K)
    let Y := B/(h*K)
    let U₀ := P*(K+h)/(K+P)
    let V₀ := Q*(K+c)/(K+Q)
    (U ≤ h ∧ V ≤ c ∧ T/K ≤ Sharp.lowCorner c h P Q X Y p b) ∨
    ((h ≤ U ∨ c ≤ V) ∧ T/K ≤ Sharp.highCorner c h P Q X Y U₀ V₀) := by
  obtain ⟨_,_,hq,ht,hsum,hb,hb'⟩ := a.cuts
  obtain ⟨hA,hB,_⟩ := a.penalty_bounds
  obtain ⟨hl,hr⟩ := a.outer_caps
  rw [← hs] at hl hr
  have hsum' : (lowerCut (flipOuter f):ℝ)+(lowerCut f:ℝ) < 1 := by rwa [add_comm]
  have hu := middle_bounds a.alt (s := s) (hs.trans_lt ht).le hsum
  have hv := middle_bounds (flipOuter_alt a.alt) (s := s) (hs.trans_lt hq).le hsum'
  have hc := sub_pos.mpr (hs.trans_lt hq)
  have hh := sub_pos.mpr (hs.trans_lt ht)
  let P := (lowerCut (flipOuter f):ℝ) + area (flipOuter f)/((lowerCut (flipOuter f):ℝ)-s)
  let Q := (lowerCut f:ℝ) + area f/((lowerCut f:ℝ)-s)
  have hP : (lowerCut (flipOuter f):ℝ)-s ≤ P := by
    unfold P
    linarith only [s.2.1,div_nonneg hB hh.le]
  have hQ : (lowerCut f:ℝ)-s ≤ Q := by
    unfold Q
    linarith only [s.2.1,div_nonneg hA hc.le]
  have hr' := a.no_ties.and a.response
  have hm := middle_charge a.meas a.alt a.pos a.lt hr' hb hs hq ht hsum (hh.le.trans hP) hl
  have hm' := middle_charge (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.pos a.lt
    (flipOuter_strict hr') (fun x y hx hy => hb' y x hy hx) hs ht hq hsum' (hc.le.trans hQ) hr
  dsimp only at hm hm'
  have hff : flipOuter (flipOuter f) = f := rfl
  rw [hff,sub_right_comm 1 (lowerCut (flipOuter f):ℝ) (lowerCut f:ℝ)] at hm'
  have hk : 0 < 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + s := by
    linarith only [hsum,s.2.1]
  exact corner_reduce (L := middleCost s f) (R := middleCost s (flipOuter f))
    hk hc hh hP hQ hA hB ⟨hu.1,hu.2.1,by linarith only [hu.2.2]⟩
    ⟨hv.1,hv.2.1,by linarith only [hv.2.2]⟩ hm hm' (a.price_control hs)

#print axioms Onset.two_corners
end Colouring.Continuum
