module

public import StrictHalfTests
public import TreeChildDirection

@[expose] public section


/-! W03. Opposite order under a continuous family of shifts forces
both traces constant. The extra term proportional to the squared
transferred mass does not affect the conclusion. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}

open Half

private lemma vanish {A B C x y:ℝ} (ha:0<A) (hb:0<B)
    (hx:0≤x) (hy:y≤0) (he:0≤x*y) (ht:∀ t:ℝ,0≤(A-t*x)*(B-t*y)+C) :
    x=0 ∧ y=0 := by
  have hw : x*y=0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) he
  have hm (t:ℝ) : t*(A*y+B*x)≤A*B+C := by
    linarith only [ht t,congrArg (fun q => t^2*q) hw]
  have h₀ : A*y+B*x=0 := by
    by_contra hn
    have hu := hm ((A*B+C+1)/(A*y+B*x))
    rw [div_mul_cancel₀ _ hn] at hu
    linarith only [hu]
  rcases mul_eq_zero.mp hw with hx|hy
  · rw [hx,mul_zero,add_zero] at h₀
    exact ⟨hx,(mul_eq_zero.mp h₀).resolve_left ha.ne'⟩
  rw [hy,mul_zero,zero_add] at h₀
  exact ⟨(mul_eq_zero.mp h₀).resolve_left hb.ne',hy⟩

lemma both_constant {s:I} {u v:I→ℝ} {a d k:ℝ} (hs:0<s)
    (hu : Measurable u) (hbu : ∀ i, |u i| ≤ 1)
    (hv : Measurable v) (hbv : ∀ i, |v i| ≤ 1)
    (hcu : ∃ c < a, ∀ i ∈ Ioo (0:I) s, u i ≤ c)
    (hcv : ∃ c < d, ∀ i ∈ Ioo (0:I) s, v i ≤ c)
    (hmu : MonotoneOn u (Ioo (0:I) s)) (hmv : AntitoneOn v (Ioo (0:I) s))
    (h : ∀ F:I→ℝ, Bounded F → (∀ i, i∉Ioo (0:I) s → F i=0) →
      let m := ∫ i,F i
      0 ≤ (d*m-moment F v)*(a*m-moment F u)+k*m^2) :
    ∀ i∈Ioo (0:I) s, u i=u (mid s) ∧ v i=v (mid s) := by
  have ha := split_order hs hu hbu hmu
  have hb := split_order hs (u:=fun i => -v i) hv.neg
    (by intro i; simpa using hbv i)
    (fun _ hx _ hy hxy => neg_le_neg (hmv hx hy hxy))
  have neg : moment (split s) (fun i => -v i) = -moment (split s) v := by
    simp [moment,integral_neg]
  rw [neg] at hb
  have hd : Bounded (split s) := ⟨split_meas s,1,split_bound s⟩
  have e : 0 ≤ moment (split s) u * moment (split s) v := by
    have e := h (split s) hd (split_vanish s)
    dsimp only at e
    rw [split_mass hs] at e
    linarith only [e]
  have z (t : ℝ) : (∫ i, addSplit s t i) = (s:ℝ) := by
    unfold addSplit
    rw [integral_add (one_int s) ((split_int s).const_mul t),
      integral_const_mul,one_mass,split_mass hs,mul_zero,add_zero]
  have ho : Bounded (one s) := ⟨one_meas s,1,one_bound s⟩
  have q (t : ℝ) := h (addSplit s t) (ho.add ((Bounded.const t).mul hd))
    (fun i hi => by
      simp only [addSplit,split_vanish s i hi,one,indicator_of_notMem hi,mul_zero,add_zero])
  dsimp only at q
  simp only [z,moment_add hu hbu,moment_add hv hbv] at q
  obtain ⟨hu₀,hv₀⟩ := vanish (C:=k*(s:ℝ)^2) (sub_pos.mpr (one_lt hs hu hbu hcu))
    (sub_pos.mpr (one_lt hs hv hbv hcv)) ha.1 (neg_nonneg.mp hb.1) e
    (fun t => by linarith only [q t])
  intro i hi
  exact ⟨ha.2 hu₀ i hi, neg_injective (hb.2 (by rw [hv₀,neg_zero]) i hi)⟩

#print axioms both_constant
end Colouring.Continuum.Residual.Arms
