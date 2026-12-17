module

public import SharpCubicData
public import StrictIntervalData
public import TreeBinary

@[expose] public section


/-! R11. Scale the actual interval comparison into the polynomial
on the height. The lower bound on Q uses a feasible binary split. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
open ZPlateau Strip Large

lemma kappa_norm {q t u e κ:ℝ} (hu : 0 < u) (hv : u=1-q-t)
    (hk : κ=(t+e)*(u*(q-e))) :
    κ*(1/u)^3=(1/u-1)^2/4-(e/u-(q-t)/u/2)^2 := by
  rw [hk]
  field_simp
  rw [hv]
  ring

set_option maxHeartbeats 800000 in
lemma equality {q t u e l κ:ℝ} (hu : 0 < u) (hv : u=1-q-t)
    (hk : κ=(t+e)*(u*(q-e))) :
    u^4*G (1/u) ((q-t)/u) (e/u) κ ((t-l)/u) = intervalGap q t u e l κ := by
  unfold G Q B D base intervalGap iscore iprim ivol imass
  dsimp only
  field_simp
  rw [hk,hv]
  ring

lemma binary_eq {q t u e κ γ:ℝ} (hu : 0 < u) (hv : u=1-q-t)
    (hk : κ=(t+e)*(u*(q-e))) :
    u^4*Q (1/u) ((q-t)/u) (e/u) =
      (Sharp.binary γ u-(1-κ)/4)/2+8*γ*u^4 := by
  unfold Q Sharp.binary
  field_simp
  rw [hk,hv]
  ring

lemma binary_floor {q t u e : ℝ} (hu : 0 < u) (hm : u ≤ 4/5) (hv : u=1-q-t)
    (hk : Sharp.κ₀=(t+e)*(u*(q-e))) :
    Q₀ ≤ Q (1/u) ((q-t)/u) (e/u) := by
  apply le_of_mul_le_mul_left _ (pow_pos hu 4)
  rw [binary_eq (γ:=gamma) hu hv hk,Sharp.κ₀,Q₀]
  have he : completedIidOptimum (volume : Measure I) ≤ Sharp.binary gamma u := by
    refine csInf_le ?_ (Tree.envelope_feasible hu hm)
    refine ⟨0, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact integral_nonneg (fun _ => by unfold edgeValue; split <;> norm_num)
  linarith only [he,mul_le_mul_of_nonneg_right (gamma_bounds.1.le.trans gamma_lower)
    (pow_nonneg hu.le 4)]

#print axioms equality
#print axioms binary_floor
end Colouring.Continuum.Residual.Cubic
