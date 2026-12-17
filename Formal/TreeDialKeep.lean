module

public import TreeDialData

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Dial
open ZPlateau Strip Split Hessian PairStep
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}
variable {E B C J₀ A Y Z:Set I} {s:I}

namespace Setup
variable (d:Setup h E B C A J₀)
include d


lemma inc_nn : ∀ᵐ p:Pair,p.1∈J₀ → 0 ≤ inc h (mark C A) p := by
  filter_upwards [ae_before d.low] with v hv hx
  apply integral_nonneg_of_ae
  filter_upwards [hv] with z hz
  by_cases ha:z∈A
  · rw [show bits h (z,v)=0 from W_false (hz.1 ha hx),mul_zero];exact le_rfl
  exact mul_nonneg (d.nn ha) (bits_bounds _ _).1

lemma out_nn (he:Y⊆E) (hf:Z⊆E) (hp:SafePatch h k Y Z B C) :
    ∀ᵐ p:Pair,p.2∈J₀ → 0 ≤ out k (mark C A) p := by
  filter_upwards [ae_after d.low,ae_after hp] with v hv hw hx
  apply integral_nonneg_of_ae
  filter_upwards [hv,hw] with z hz hw
  by_cases ha:z∈A
  · have hh : k (v.1,v.2,z)≠true := fun e => disjoint_left.mp d.aj ha
      (d.ej (hf (hw.1 (hz.2 hx ha) e).2.2))
    rw [show bits k (v.1,v.2,z)=0 from W_false hh,mul_zero];exact le_rfl
  exact mul_nonneg (d.nn ha) (bits_bounds _ _).1

lemma inc_zero : ∀ᵐ p:Pair,p.1∈E → p.2∈E → inc h (mark C A) p=0 := by
  filter_upwards [ae_before d.low,ae_before d.top] with v hv hw hx hy
  apply integral_eq_zero_of_ae
  filter_upwards [hv,hw] with z hz hw
  by_cases ha:z∈A
  · exact mul_eq_zero_of_right _ (W_false (hz.1 ha (d.ej hx)))
  by_cases hc:z∈C
  · exact mul_eq_zero_of_right _ (W_false (hw hc hx hy))
  simp [mark,ha,hc]

lemma out_eq (he:Y⊆E) (hf:Z⊆E) (hp:SafePatch h k Y Z B C) :
    ∀ᵐ p:Pair,p.1∈E → p.2∈C → ∀ᵐ z,k (p.1,p.2,z)=h (p.1,p.2,z) := by
  filter_upwards [ae_after hp] with v hv hx hy
  filter_upwards [hv] with z hz
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hh => by_contra (fun hn => disjoint_left.mp d.be (hz.1 hn hh).1 hx),
    fun hh => by_contra (fun hn => disjoint_left.mp d.ce hy (hf (hz.2 hh hn).2.1))⟩

theorem no_drop (he:Y⊆E) (hf:Z⊆E) (hk:Measurable k) (ho:Optimal 0 k)
    (hp:SafePatch h k Y Z B C) : ∀ᵐ v:T,h v=true → k v=true := by
  have hs := measurePreserving_snd (α:=I) (β:=Pair) (μ:=volume) (ν:=volume)
  apply keep d.meas hk d.opt ho d.mark_bd d.mark_zero
  filter_upwards [hp,Residual.Arms.at_first d.inc_nn,hs.quasiMeasurePreserving.ae (d.out_nn he hf hp),
    Residual.Arms.at_first d.inc_zero,d.after,hs.quasiMeasurePreserving.ae (d.out_eq he hf hp),
    hs.quasiMeasurePreserving.ae (ae_after d.low)] with v hv hn hd hz ha hw hl
  constructor
  · intro h₀ h₁
    obtain ⟨hx,hy,hz⟩ := hv.1 h₀ h₁
    exact ⟨d.atB hx,d.atE (he hy),d.atE (hf hz),add_nonneg (hn (d.bj hx)) (hd (d.ej (hf hz)))⟩
  intro h₀ h₁
  obtain ⟨hx,hy,hu⟩ := hv.2 h₀ h₁
  obtain ⟨hh,hj⟩ := ha (he hx) (hf hy) hu h₀
  have heq := hw (hf hy) hu
  refine ⟨d.atE (he hx),d.atE (hf hy),d.atC hu,?_,?_⟩
  · rw [hz (he hx) (hf hy),zero_add]
    apply integral_eq_zero_of_ae
    filter_upwards [heq,hj,hl] with z h' he hl
    have H (h:h (v.2.1,v.2.2,z)≠true) : bits k (v.2.1,v.2.2,z)=0 := W_false (fun e => h (h'.symm.trans e))
    by_cases hc:z∈C
    · exact mul_eq_zero_of_right _ (H (he hc))
    by_cases ha:z∈A
    · exact mul_eq_zero_of_right _ (H (hl.2 (d.cj hu) ha))
    simp [mark,ha,hc]
  have he : out k 1 v.2 = D h v.2.1 v.2.2 := by
    refine Eq.trans ?_ (Collapse.int_out d.meas v.2)
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    cases he:h (v.2.1,v.2.2,z) <;>simp [bits,event,indicator,hz,he]
  have hj : inc h 1 (v.1,v.2.1) = N h v.1 v.2.1 := by
    simp only [inc,Pi.one_apply,one_mul]; exact Collapse.int_in d.meas (v.1,v.2.1)
  simp only [priceDiff,hj,he,Pi.one_apply,integral_const,probReal_univ,one_smul]
  change N h v.1 v.2.1+D h v.2.1 v.2.2<1 at hh
  linarith only [hh]

#print axioms no_drop
end Setup
end Colouring.Continuum.Dial
