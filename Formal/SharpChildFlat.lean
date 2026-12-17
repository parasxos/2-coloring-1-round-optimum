module

public import SharpChildSix
public import SharpChildDiscriminant

@[expose] public section


/-! W12 and W18. The two axis equations and the positive terminal
comparison share the same strict discriminant estimate. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Flat
variable {U H K q t b A B C : ℝ}

lemma raw_estimate (hu:0<U) (h₁:0.103*U≤H) (h₂:H≤0.127*U)
    (ht:0.28*U≤t) (ht':t≤0.56*U)
    (hq:0≤q) (hq':q≤0.56*U) (hd:q-t≤0.23*U) (hs:q+t≤U)
    (he:K=U+2*H-q-t) :
    1.5*H*U+H^2+0.013*U^2*q^2/(4*(U/16)*(K-U/16)) <
      (t-0.013*U^2/K)*(K+q) := by
  have hh := estimate ((le_div_iff₀ hu).mpr h₁) ((div_le_iff₀ hu).mpr h₂)
    ((le_div_iff₀ hu).mpr ht) ((div_le_iff₀ hu).mpr ht') (div_nonneg hq hu.le)
    ((div_le_iff₀ hu).mpr hq')
    (by rw [←sub_div,div_le_iff₀ hu]; exact hd)
    (by rw [←add_div,div_le_iff₀ hu,one_mul];exact hs)
  have hk : 0<K := by linarith only [hu,h₁,he,hs]
  have hw : 0<K-U/16 := by linarith only [hu,h₁,he,hs]
  have hd' : slack (H/U) (t/U) (q/U)=K/U := by unfold slack;rw [he];field_simp
  unfold bound at hh
  rw [hd',show K/U-1/16=(K-U/16)/U by field_simp] at hh
  have ht'' : t/U*(1+2*(H/U)-t/U)=t/U*((K+q)/U) := by rw [he];field_simp;ring
  rw [ht''] at hh
  have hwx27 : 0<K*16-U := by linarith only [hw]
  field_simp at hh ⊢
  linarith only [hh]

theorem strict (hu:0<U) (h₁:0.103*U≤H) (h₂:H≤0.127*U)
    (ht:0.28*U≤t) (ht':t≤0.56*U) (hq:0≤q) (hq':q≤0.56*U) (hd:q-t≤0.23*U)
    (hs:q+t≤U) (he:K=U+2*H-q-t) (hb:0≤b)
    (ha:0≤A) (hb':0≤B) (htot:A+B≤0.013*U^2)
    (htop:0≤K*(q-t-b)-A+B)
    (hc:C+K*(q-b-A/K)≤1.5*H*U+H^2) :
    C < (q-b-A/K)*(t+b-B/K)-0.013*U^2*q^2/(4*(U/16)*(K-U/16)) := by
  have hk : 0<K := by linarith only [hu,h₁,he,hs]
  have hx : 0≤q-t-b-A/K+B/K := by field_simp;linarith only [htop]
  have hy : 0≤K+q-t := by linarith only [hu,h₁,he,ht']
  have hl : (t-0.013*U^2/K)*(K+q)≤(t-B/K)*(K+q-A/K) := by
    field_simp
    linarith only [mul_nonneg ha hb',mul_nonneg (mul_nonneg ha hk.le) hy,
      mul_nonneg (sub_nonneg.mpr htot) (mul_nonneg hk.le (add_nonneg hk.le hq))]
  have hh := raw_estimate hu h₁ h₂ ht ht' hq hq' hd hs he
  linarith only [hc,hh,hl,mul_nonneg hx (add_nonneg hk.le hb)]

#print axioms strict
end Colouring.Continuum.Residual.Localize.Flat
