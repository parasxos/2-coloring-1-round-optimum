module

public import LargeLimit
public import LargeRaise
public import LargeSum
public import SharpLargeBridge

@[expose] public section


/-! A12 and A13. The price at the initial trace follows from the
exact finite comparison on every interval, by a one-sided limit. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

open scoped Topology

def rate (f g : Rule) (z : ℝ) :=
  bCut f*(u g*(q g-t g-bCut f)-area f) +
    z*((u g*(q g-t g)-area f)/2-u g*bCut f-u g*z/3)

lemma rate_eq (f g : Rule) (z : ℝ) :
    excess f g (bCut f+z) - excess f g (bCut f) = z*rate f g z := by
  unfold excess rate
  ring

include a b c
lemma sample_gain (hd : edge g ≤ d) (hu : d < σ l) :
    ∃ x ∈ Ioo d (σ l), rate f g ((σ l:ℝ)-d) - ((σ l:ℝ)-d) ≤ actual g x-baseline f g x := by
  by_contra! h
  have hh : (∫ x in Ioo d (σ l), actual g x-baseline f g x) ≤
      ∫ _ in Ioo d (σ l), rate f g ((σ l:ℝ)-d) - ((σ l:ℝ)-d) :=
    setIntegral_mono_on ((actual_int a.flat.meas).sub (baseline_int f g)).integrableOn
      (integrable_const _) measurableSet_Ioo (fun x hx => (h x hx).le)
  rw [setIntegral_const,smul_eq_mul,massIoo hu.le,mul_sub,← rate_eq] at hh
  have he := (integrated_gain a b c hd hu).trans hh
  exact (sub_lt_self _ (mul_self_pos.mpr (sub_ne_zero.mpr ((show (d:ℝ) < σ l from hu).ne')))).not_ge he

theorem trace_floor (hl : (l:ℝ) < t f) :
    bCut f*(u g*(q g-t g-bCut f)-area f) ≤ trace g l-baseline f g (σ l) := by
  have hh : edge g < σ l := unitInterval.symm_lt_symm.mpr (show (l:ℝ)<t g from hl.trans_eq a.t_eq.symm)
  obtain ⟨z,_,hz,hz'⟩ := exists_seq_strictMono_tendsto' hh
  choose v hv hv' using fun n => sample_gain a b c (hz n).1.le (hz n).2
  have h : Approach v (σ l) := ⟨fun n => (hv n).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hz' tendsto_const_nhds
      (fun n => (hv n).1.le) (fun n => (hv n).2.le)⟩
  have hd : Tendsto (fun n => (σ l:ℝ)-(z n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using (tendsto_const_nhds (x:=(σ l:ℝ))).sub
      (continuous_subtype_val.continuousAt.tendsto.comp hz')
  have hf := ((show Continuous (rate f g) by unfold rate; fun_prop).continuousAt.tendsto.comp hd).sub hd
  have hb := (show Continuous (baseline f g) by unfold baseline; fun_prop).continuousAt.tendsto.comp h.tends
  have ht := le_of_tendsto_of_tendsto' hf ((limit_actual a.flat.meas a.flat.alt h).sub hb) hv'
  simpa only [rate,zero_mul,add_zero,sub_zero] using ht

theorem large_active (hd : 0.08 < q f-t f) (hl : (l:ℝ)<t f) : Active f g l :=
  active a b (prefix_bound a b c hd hl) (trace_floor a b c hl)

#print axioms trace_floor
#print axioms large_active
end Colouring.Continuum.Large
