module

public import SharpMatchSource

@[expose] public section


/-! K08. Convert the active pair inequality into a price-independent
upper bound on the clipped area coefficient. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
variable {k:Rule} {r:I}

def active (k:Rule) (r:I) (v η:ℝ) : Prop :=
  ∃ Y:ℝ, 0<Y ∧ Y≤1-q k ∧ v*Y-v^2/2 ≤
    (q k-r)*Y-q k*coreF k r-η*(r:ℝ)+max (Y-(q k-r)) 0^2/4

def limit (d:ℝ):=max d (1/8+2*d/5)

private lemma extrapolate {K D R F v η Y L:ℝ} (hd:0≤D) (he:D<K)
    (hu:Y≤K+F) (hv:v≤F) (hL:F-v≤L)
    (ht:v*Y-v^2/2 ≤ (F+D)*Y-(F+D+R)*F-η*R+max (Y-(F+D)) 0^2/4) :
    F^2/2+R*(F+η)≤ (K+D)^2/4+K*L+L^2/2 := by
  have hm:=pow_le_pow_left₀ (le_max_right (Y-(F+D)) 0)
    (show max (Y-(F+D)) 0≤K-D from max_le (by linarith only [hu]) (sub_nonneg.mpr he.le)) 2
  have hp:=sub_nonneg.mpr hv
  linarith only [ht,hm,pow_le_pow_left₀ hp hL 2,
    mul_le_mul_of_nonneg_left hL (hd.trans he.le),
    mul_nonneg (add_nonneg hp hd) (sub_nonneg.mpr hu)]

lemma active_bound (a:Source k r) {v η:ℝ} (hv:v≤ coreF k r)
    (hL:coreF k r-v ≤ max (coreD k) (coreK k r/8+2*coreD k/5))
    (ht:active k r v η) :
    (coreF k r/coreK k r)^2/2+(r:ℝ)*(coreF k r+η)/coreK k r^2 ≤
      (1+coreD k/coreK k r)^2/4+limit (coreD k/coreK k r)+limit (coreD k/coreK k r)^2/2 := by
  obtain ⟨Y,_,hu,ht⟩:=ht
  have hk:=a.positive
  have hl : limit (coreD k/coreK k r)=max (coreD k) (coreK k r/8+2*coreD k/5)/coreK k r := by
    unfold limit
    rw [← max_div_div_right hk.le]
    congr 1
    field_simp
  have he:=extrapolate (K:=coreK k r) (D:=coreD k) (R:=(r:ℝ)) (F:=coreF k r) (η:=η)
    (sub_nonneg.mpr a.pins.order.le) (by unfold coreD coreK;linarith only [a.mid])
    (show Y≤_ from by unfold coreF coreK;linarith only [hu]) hv hL
    (by rw [show coreF k r+coreD k=q k-r by unfold coreF coreD;ring,sub_add_cancel]; exact ht)
  rw [hl]
  generalize max (coreD k) (coreK k r/8+2*coreD k/5) = L at *
  field_simp
  linarith only [he]

#print axioms active_bound
end Colouring.Continuum.Residual.Arms.Step
