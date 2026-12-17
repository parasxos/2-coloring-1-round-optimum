module

public import BinaryRoot

@[expose] public section


/-!
Sharp deletion and the F10 directional obstruction. The normalized
deleted rule gives a bound in terms of the true zero-price optimum,
before substituting any formula for that optimum.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring

open Tree Continuum

theorem Sharp.Deletion.exact_estimate {q t d : ℝ} (h : Sharp.Deletion q t d) (hd : d < 1) :
    (8*gamma-(1+3*Sharp.κ₀)/24)*(1-d)^4 ≤ d^2*((q-d)*(t-d)+2*(1-d)*d/3) := by
  obtain ⟨s,f,hs,hf,hsub,he⟩ := h
  have hs' : s < 1 := unitInterval.coe_lt_one.mp (hs.trans_lt hd)
  obtain ⟨g,hg,hm,hj⟩ := Tree.unscale hs' hf hsub
  rw [hs] at hm hj
  rw [hm,hj] at he
  obtain ⟨_,_,_,hl,_⟩ := attainment
  have h₁ : completedIidOptimum (volume : Measure I) ≤ 1 - 2*Tree.M g + 2*Tree.J g :=
    hl.csInf_eq.le.trans (hl.2 (event_score hg))
  unfold Sharp.κ₀
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1-d)^4)]

namespace Continuum.Onset
variable {f : Continuum.Rule} {τ k : ℝ}

theorem exact_deletion (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    (8*gamma-(1+3*Sharp.κ₀)/24)*τ^4 ≤ d^2*((q-d)*(t-d)+2*τ*d/3) := by
  let s : I := ⟨1-τ,sub_nonneg.mpr a.lt.le,sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  obtain ⟨hl,hr⟩ := a.low_class hs (a.high_rectangle hs)
  have he := (Removal.deletion a hs hl hr).exact_estimate (by linarith [a.pos])
  rwa [sub_sub_cancel] at he

theorem binary_deletion (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    (8*gamma-(1+3*(((1-k)/2)^2*k))/24)*τ^4 ≤ d^2*((q-d)*(t-d)+2*τ*d/3) := by
  have he := a.exact_deletion
  unfold Sharp.κ₀ at he
  rwa [hB,hk.euler] at he

theorem directional_bound (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let A := area f
    let B := area (flipOuter f)
    let m := M (event f)
    d*|(1-q-t)*(q-t)-A+B| ≤ 2*m-τ-d*(q*(1-q)+t*(1-t)-A-B) := by
  have he := a.no_excess hk hB
  have hm := (a.contact.moments a.pos).1
  dsimp only at he ⊢
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let A := area f
  let B := area (flipOuter f)
  have h1 := (mul_le_mul_of_nonneg_left (le_max_left (q*(1-q)-A) (t*(1-t)-B))
    (sub_nonneg.mpr a.lt.le)).trans he
  have h2 := (mul_le_mul_of_nonneg_left (le_max_right (q*(1-q)-A) (t*(1-t)-B))
    (sub_nonneg.mpr a.lt.le)).trans he
  dsimp only [q,t,A,B] at h1 h2
  rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (sub_nonneg.mpr a.lt.le)]
  exact max_le (by linarith only [hm,h1]) (by linarith only [hm,h2])

/-- The rational coefficient ceiling used in the revised F08 test. -/
theorem deletion_ceiling (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let κ := 0.2554*0.7446^2/4
    gamma ≤ (1+3*κ)/192+d^2*((q-d)*(t-d)+2*τ*d/3)/(8*τ^4) := by
  have hh : ((1-k)/2)^2*k ≤ 0.2554*0.7446^2/4 := by
    have hu := hk.upper
    have hpos : 0 ≤ 1-2*0.2554-2*k+0.2554^2+0.2554*k+k^2 := by
      linarith only [hu,hk.lower,sq_nonneg k]
    linarith only [mul_nonneg (sub_nonneg.mpr hu.le) hpos]
  have he := a.binary_deletion hk hB
  dsimp only at he ⊢
  apply sub_le_iff_le_add'.mp
  rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos a.pos 4))]
  linarith only [he,mul_le_mul_of_nonneg_right hh (pow_pos a.pos 4).le]

/-- The exact coordinates of the top correction in alt-delta §1. -/
theorem midpoint_directional (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let w := (q+t)/2
    let D := q-t
    let d := 1-τ
    let E := area f + area (flipOuter f)
    d*|(1-2*w)*D-E+2*area (flipOuter f)| ≤
      d-1/3+64*gamma*τ^3-d*(2*w*(1-w)-D^2/2-E) := by
  have h := a.directional_bound hk hB
  dsimp only at h ⊢
  rw [(a.contact.moments a.pos).1] at h
  have harg (q t A B : ℝ) :
      (1-2*((q+t)/2))*(q-t)-(A+B)+2*B = (1-q-t)*(q-t)-A+B := by ring
  rw [harg]
  linarith only [h]

#print axioms deletion_ceiling
#print axioms midpoint_directional
#print axioms exact_deletion
#print axioms binary_deletion
#print axioms directional_bound
end Continuum.Onset
end Colouring
