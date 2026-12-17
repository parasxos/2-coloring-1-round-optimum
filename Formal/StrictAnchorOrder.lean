module

public import StrictAnchorRaw

@[expose] public section


/-! W00. The same strict discriminant covers either orientation, including zero terminal width. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def JointCap (f g:Rule) (l:I) (Q T F x₀:ℝ) : Prop :=
  let X:=Q-A₀ g l/K₀ g l
  let Y:=T-B₀ g l/K₀ g l
  0<X ∧ 0<Y ∧ X≤F ∧ Y≤F ∧
  pen f g l x₀ < X*Y-0.013*(u g)^2*F^2/(4*(u g/16)*(K₀ g l-u g/16))

lemma corridor {U H q t d A B K C:ℝ}
    (hu:0<U) (h₁:0.103*U≤H) (h₂:H≤0.127*U)
    (ht:0.28*U≤t) (ht':t≤0.56*U) (hq:0≤q) (hq':q≤0.56*U) (hd:q-t≤0.23*U)
    (hs:q+t≤U) (he:K=U+2*H-q-t) (hb:0≤d)
    (ha:0≤A) (hb':0≤B) (htot:A+B≤0.013*U^2)
    (htop:0≤K*(q-t-d)-A+B)
    (hc:C+K*(q-d-A/K)≤1.5*H*U+H^2) :
    let X:=q-d-A/K
    let Y:=t+d-B/K
    0<X ∧ 0<Y ∧ X≤q ∧ Y≤q ∧
    C < X*Y-0.013*U^2*q^2/(4*(U/16)*(K-U/16)) := by
  intro X Y
  have hk : 0.206*U≤K := by linarith only [he,hs,h₁]
  have hp : 0<K := by linarith only [hu,hk]
  have hw : 0<t-B/K := by
    rw [sub_pos,div_lt_iff₀ hp]
    linarith only [ha,htot,sq_pos_of_pos hu,
      mul_le_mul ht hk (by positivity) (by linarith only [hu,ht])]
  have he' : t-B/K≤X := by unfold X;field_simp;linarith only [htop]
  have hu' : Y≤q := by
    unfold Y
    field_simp
    linarith only [ha,htop]
  exact ⟨hw.trans_le he',by unfold Y;linarith only [hw,hb],
    (sub_le_self _ (div_nonneg ha hp.le)).trans (sub_le_self _ hb),
    hu',Localize.Flat.strict hu h₁ h₂ ht ht' hq hq' hd hs he hb ha hb' htot htop hc⟩

include a b c
theorem forward_cap {δ:ℝ} (hd:0≤δ)
    (ht:0≤K₀ g l*(β g l-α g l-δ)-A₀ g l+B₀ g l) :
    JointCap f g l (β g l-δ) (α g l+δ) (β g l) (β g l-δ-A₀ g l/K₀ g l) := by
  obtain ⟨hl,hh,hk,_⟩ := midpoint_bounds a b c
  have he := Swap.bounds a b c
  have hw := Mark.wide a b c
  exact corridor (upos a.term.sel) hl hh he.alpha_min.le
    (by linarith only [hw.αmax,upos a.term.sel]) (β_pos a c).le he.beta_max.le he.upper.le
    (by linarith only [c.total]) hk hd (A_nn a b c) (B_nn a b c) he.joint.le ht (penalty_cap a b c _)

theorem reverse_cap {δ:ℝ} (hd:0≤δ)
    (ht:0≤K₀ g l*(α g l-β g l-δ)-B₀ g l+A₀ g l) :
    JointCap f g l (β g l+δ) (α g l-δ) (α g l) (α g l-δ-B₀ g l/K₀ g l) := by
  obtain ⟨hl,hh,hk,_⟩ := midpoint_bounds a b c
  have he := Swap.bounds a b c
  have hw := Mark.wide a b c
  have hu := upos a.term.sel
  have hi := corridor (q:=α g l) (t:=β g l) hu hl hh
    (by linarith only [he.beta_min,hu]) he.beta_max.le
    (α_pos c).le (by linarith only [hw.αmax,hu]) (by linarith only [hu,he.lower])
    c.total.le (K:=K₀ g l) (by linarith only [hk]) hd (B_nn a b c) (A_nn a b c)
    (by linarith only [he.joint]) ht (penalty_cap a b c _)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hi
  exact ⟨h₂,h₁,h₄,h₃,by linarith only [h₅]⟩

#print axioms forward_cap
#print axioms reverse_cap


end Colouring.Continuum.Residual.Arms
