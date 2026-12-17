module

public import SharpAbsorb

@[expose] public section


/-! A single absorption step with the explicit scalar bounds of
alt-delta §4. The directional lower estimate is used only after
the binary identity has been supplied. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ k R U : ℝ}

theorem Onset.absorb (o : Onset τ f)
    (hk : Sharp.BinaryMinimum gamma k)
    (hBinary : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k)
    (hR : 0 ≤ R) (hu : directionCost f τ ≤ U)
    (hr : commonArea f + area (flipOuter f) ≤ R*directionCost f τ) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let u := 1-q-t
    let K := u+d
    let D := q-t
    let c := q-d
    let h := t-d
    let A := area f
    let B := area (flipOuter f)
    let E := A+B
    let P := t+B/h
    let Q := q+A/c
    let m₀ := Sharp.minBound K c h P Q A B
    let C := max P Q/(h*K)
    let C' := (max P Q+m₀)/(h*K)
    let r₀ := min (min E ((h*E+D*B)/c)) (R*U)
    let z₀ := U/d
    let θ := Sharp.absorption K d D C C' R z₀ r₀
    Sharp.highBound K q t d P Q A B < 0 → m₀+Q*B/(h*K) ≤ h →
    θ < 1 → directionCost f τ ≤ Sharp.absorbed K d θ*D^2 := by
  intro q t d u K D c h A B E P Q m₀ C C' r₀ z₀ θ hhigh hgap habs
  let T := directionCost f τ
  let r := commonArea f+B
  let ζ := u*D-A+B
  have hd : 0 < d := sub_pos.mpr o.lt
  have hD : 0 ≤ D := sub_nonneg.mpr o.orient
  have hK : 0 < K := by unfold K u q t; linarith only [o.cuts.2.2.2.2.1,hd]
  have hc : 0 < c := sub_pos.mpr o.cuts.2.2.1
  have hh : 0 < h := sub_pos.mpr o.cuts.2.2.2.1
  obtain ⟨hA,hB,_⟩ := o.penalty_bounds
  obtain ⟨ha,ha',hA',_⟩ := o.common_area_bounds
  have hp : 0 ≤ P := add_nonneg (lowerCut (flipOuter f)).2.1 (div_nonneg hB hh.le)
  have hq : 0 ≤ Q := add_nonneg (lowerCut f).2.1 (div_nonneg hA hc.le)
  have ht : d*|ζ| ≤ T := o.directional_bound hk hBinary
  have hT := (mul_nonneg hd.le (abs_nonneg ζ)).trans ht
  have hz : |ζ| ≤ z₀ := (le_div_iff₀' hd).mpr (ht.trans hu)
  have he : r ≤ E := by unfold r E A B; linarith only [hA']
  have he' : r ≤ (h*E+D*B)/c := by
    have ha'' : commonArea f ≤ h*A/c := ha'
    rw [le_div_iff₀ hc] at ha'' ⊢
    unfold r E D c h
    unfold c h at ha''
    linarith only [ha'']
  have hw : r ≤ r₀ := le_min (le_min he he') (hr.trans (mul_le_mul_of_nonneg_left hu hR))
  let s : I := ⟨d,hd.le,sub_le_self _ o.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  have hm : 0 ≤ m₀ := by
    have h₀ : 0 ≤ max P Q := hp.trans (le_max_left _ _)
    have h₁ : 0 ≤ E := add_nonneg hA hB
    have h₂ : 0 ≤ c-h := by unfold c h; unfold D at hD; linarith only [hD]
    have h₃ : 0 ≤ max 1 (P/c) := zero_le_one.trans (le_max_left _ _)
    have h₄ : 0 ≤ max (-(c-h)+max 1 (Q/h)*E/K) 0 := le_max_right _ _
    change 0 ≤ (4*(c-h+max 1 (P/c)*E/K+max (-(c-h)+max 1 (Q/h)*E/K) 0)+
      2*(max P Q/(h*K)*E))/3
    positivity
  have hC : 0 ≤ C' := div_nonneg
    (add_nonneg (hp.trans (le_max_left _ _)) hm) (mul_pos hh hK).le
  have h₁ : T/K ≤ Sharp.refinedBound K D h A B P Q (commonArea f) m₀ :=
    (o.refined_of_high_neg hs hT hhigh hgap).2
  have h₂ : K*D-A+B = d*D+ζ := by unfold K ζ; ring
  dsimp only [Sharp.refinedBound] at h₁
  rw [h₂] at h₁
  exact Sharp.absorption_step hK hd hD (add_nonneg ha hB) hC hz hw ht hr h₁ habs

#print axioms Onset.absorb
end Colouring.Continuum
