module

public import StrictStripeCentral

@[expose] public section


/-! A03. Use a fixed tangent to the central shell charge.
Clipping the price at one tenth gives uniform rational constants. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Hessian Child
variable {f : Rule} {q t : I}

private lemma floor_arith {l k h m H L B P : ℝ} (hl : 0<l) (hk : 0.25 ≤ k)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hb : 0 ≤ B) (hc : 1-k/l ≥ 0)
    (hm : m ≤ l) (hu : l ≤ h+0.27) (hh : h ≤ l-k) (hp : 0.1-h ≤ P)
    (hw : h*m-H ≤ l^2*B)
    (he : k*l^2*(min (1-k/l) B * B) ≤ L) :
    m ≤ 10*H+3.7*P+730*L+0.0188 := by
  have hk' : 0 ≤ k := by linarith
  have hL : 0 ≤ L := le_trans (by positivity) he
  let d := (m-10*H-3.7*P)*10/37
  rcases le_or_gt d 0 with hd|hd
  · unfold d at hd
    linarith only [hd,hL]
  have hw' : l*d ≤ h*m-H := by
    have e : m = 3.7*d+10*H+3.7*P := by unfold d;ring
    rcases le_or_gt 0.1 h with h'|h'
    · have h₀ : 0 ≤ h := by linarith
      linarith only [mul_le_mul_of_nonneg_right (show l≤3.7*h by linarith only [hu,h']) hd.le,
        mul_le_mul_of_nonneg_right h' hH,mul_nonneg h₀ hP,congrArg (fun x => h*x) e]
    have h₀ : l ≤ 0.37 := by linarith only [hu,h']
    linarith only [e,mul_le_mul_of_nonneg_right h₀ hd.le,
      mul_le_mul_of_nonneg_left h₀ hP,
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h'.le),mul_le_mul_of_nonneg_right hp hl.le]
  have h₁ : d ≤ l*B := le_of_mul_le_mul_left
    (by linarith only [hw',hw] : l*d ≤ l*(l*B)) hl
  have h₂ : d ≤ l*(1-k/l) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hl.ne']
    have h₀ : 0 ≤ m := by unfold d at hd;linarith
    apply le_of_mul_le_mul_left _ hl
    linarith only [hw',mul_le_mul_of_nonneg_right hh h₀,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ l-k by
        have h₃ : k/l ≤ 1 := by linarith only [hc]
        exact sub_nonneg.mpr ((div_le_one hl).mp h₃)),hH]
  have h₃ : d ≤ l*min (1-k/l) B := by rw [mul_min_of_nonneg _ _ hl.le]; exact le_min h₂ h₁
  have h₄ : 0.25*d^2 ≤ L := by
    apply le_trans _ he
    rw [show k*l^2*(min (1-k/l) B*B) = k*((l*min (1-k/l) B)*(l*B)) by ring,sq d]
    exact mul_le_mul hk (mul_le_mul h₃ h₁ hd.le (hd.le.trans h₃)) (by positivity) hk'
  have h₅ : 3.7*d ≤ 730*L+0.0188 := by
    linarith only [h₄,sq_nonneg (365*d-3.7)]
  unfold d at h₅
  linarith only [h₅]

def toll (v : I) := max (0.735-(v:ℝ)) 0

def penalty (f : Rule) (hq : q<1) (t : I) :=
   (1-(q:ℝ))^3 * Child.raw (inward f hq) ((1-2*(q:ℝ))/(1-(q:ℝ))) t

lemma floor_bound (hf : Measurable f) (ha : Alternating f) (hq : q<1)
    {w m H : ℝ} (hw : 0.365 < w) (hwq : w ≤ (q:ℝ)) (hq' : (q:ℝ)<0.375)
    (ht : t<1) (hv : 0.7 ≤ (rank hq t:ℝ)) (hH : 0 ≤ H)
    (hm : m ≤ (rank hq t:ℝ)-q)
    (he : (w+(rank hq t:ℝ)-1)*m-H ≤ central f q (rank hq t)) :
    m ≤ 10*H+3.7*toll (rank hq t)+730*penalty f hq t+0.0188 := by
  let S := Child.slice (inward_meas hf hq) (inward_alt ha hq) t
  let s := 1-(q:ℝ)
  let k := 1-2*(q:ℝ)
  let l := (rank hq t:ℝ)-q
  have ht' : 0 < 1-(t:ℝ) := sub_pos.mpr ht
  have hs : 0<s := sub_pos.mpr hq
  have hk : 0.25 ≤ k := by unfold k;linarith
  have hkp : 0<k := by linarith
  have hl : 0<l := by unfold l;linarith
  have el : l=s*(1-(t:ℝ)) := by unfold l s;rw [rank_val];ring
  have hz : 1.21*k ≤ l := by unfold l k;linarith only [hw,hwq,hv]
  have z : 1.21 ≤ (1-(t:ℝ))/(k/s) := by
    rw [le_div_iff₀ (by positivity)]
    rw [el] at hz
    field_simp
    linarith only [hz]
  have eq : 1/((1-(t:ℝ))/(k/s)) = k/l := by rw [el];field_simp
  have := prob ht
  rw [central_eq hf ha hq ht] at he
  refine floor_arith (l:=l) (k:=k) hl hk hH (le_max_right _ _) (S.nonneg (law t)) ?_ hm
    ?_ ?_ ?_ he ?_
  · have h₀ : k/l ≤ 1 := (div_le_one hl).mpr (by linarith)
    exact sub_nonneg.mpr h₀
  · unfold l;linarith
  · unfold l k;linarith
  · exact le_trans (by linarith only [hw]) (le_max_left _ _)
  have he' := S.central (law t) z
  rw [eq] at he'
  have hu := (le_add_of_nonneg_right (S.charges_nonneg (law t) _)).trans he'
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hkp.le (sq_nonneg l))).trans_eq ?_
  change k*l^2*S.deficit (law t) ((1-(t:ℝ))/(k/s)) =
    s^3*Child.raw (inward f hq) (k/s) t
  rw [scale_eq (inward_meas hf hq) (inward_alt ha hq) ht (by positivity),el]
  unfold S
  field_simp

#print axioms floor_bound
end Colouring.Continuum.Stripe
