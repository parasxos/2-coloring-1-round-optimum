module

public import StrictShellCutoff

@[expose] public section


/-! A07. Resolve the limiting omissions into the paid and free parts of the low band. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
variable {δ : ℝ} {M : ℕ → Marker}

def paid (f g : Rule) := {v:Pair | t g+vm f < (v.2:ℝ)}
def total (g : Rule) (l : I) := row (lowerCut (flipOuter g)) (lowerCut g) (incomingTrace g l)
def fees (f g : Rule) (l : I) :=
  row (lowerCut (flipOuter g)) (lowerCut g) ((paid f g).indicator (incomingTrace g l))

lemma paid_meas (f g : Rule) : MeasurableSet (paid f g) :=
  measurableSet_lt measurable_const measurable_snd.subtype_val

lemma total_bd (hg : Measurable g) (l : I) : Bounded (total g l) :=
  row_bd (incoming_bd hg l) _ _

lemma fees_bd (f : Rule) (hg : Measurable g) (l : I) : Bounded (fees f g l) :=
  row_bd ((incoming_bd hg l).indicator (paid_meas f g)) _ _

lemma fees_box (a : Endpoint f g e X s m) (l ξ : I) :
    0 ≤ total g l ξ-fees f g l ξ ∧ 0 ≤ fees f g l ξ ∧
      total g l ξ-fees f g l ξ ≤ vm f ∧ total g l ξ ≤ q g-t g := by
  have hh := a.flat.meas
  have hv := vm_nonneg a.active.sel
  have ht : t g+vm f ≤ q g := by
    rw [a.t_eq,a.q_eq]
    linarith only [a.active.proj.less,(lt_min_iff.mp a.vm_cap).2]
  let r:I := ⟨t g+vm f,add_nonneg (lowerCut _).2.1 hv,ht.trans (lowerCut g).2.2⟩
  have h₀ : Integrable (fun z => incomingTrace g l (ξ,z)) volume :=
    ((incoming_bd hh l).comp (measurable_const.prodMk measurable_id)).int
  have h₁ : Integrable (fun z => (paid f g).indicator (incomingTrace g l) (ξ,z)) volume :=
    (((incoming_bd hh l).indicator (paid_meas f g)).comp (measurable_const.prodMk measurable_id)).int
  have h₂ : fees f g l ξ ≤ total g l ξ := by
    refine setIntegral_mono_on h₁.integrableOn h₀.integrableOn measurableSet_Ioo ?_
    intro z _
    by_cases h : (ξ,z)∈paid f g
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact (ind_box _ _).1
  refine ⟨sub_nonneg.mpr h₂,?_,?_,?_⟩
  · apply integral_nonneg
    intro z
    dsimp only [Pi.zero_apply]
    by_cases h : (ξ,z)∈paid f g
    · rw [indicator_of_mem h]
      exact (ind_box _ _).1
    rw [indicator_of_notMem h]
  · have he : total g l ξ-fees f g l ξ ≤ volume.real (Ioc (lowerCut (flipOuter g)) r) := by
      rw [total,fees,row,row,← integral_sub h₀.integrableOn h₁.integrableOn,
        ← integral_indicator_one measurableSet_Ioc]
      apply le_trans _ (setIntegral_le_integral (s:=band g)
        ((integrable_const 1).indicator measurableSet_Ioc) (Eventually.of_forall fun _ => (ind_box _ _).1))
      refine setIntegral_mono_on (h₀.integrableOn.sub h₁.integrableOn)
        ((integrable_const 1).indicator measurableSet_Ioc).integrableOn measurableSet_Ioo ?_
      intro z hz
      by_cases h : (ξ,z)∈paid f g
      · rw [indicator_of_mem h,sub_self]
        exact (ind_box _ _).1
      rw [indicator_of_notMem h,sub_zero,
        indicator_of_mem (show z∈Ioc (lowerCut (flipOuter g)) r from ⟨hz.1,le_of_not_gt h⟩)]
      exact (ind_box _ _).2
    rw [measureReal_def,unitInterval.volume_Ioc,
      show (r:ℝ)-(lowerCut (flipOuter g):ℝ)=vm f from add_sub_cancel_left _ _,
      ENNReal.toReal_ofReal hv] at he
    exact he
  · have he : total g l ξ ≤ ∫ _ in band g, (1:ℝ) :=
      setIntegral_mono_on h₀.integrableOn (integrable_const _) measurableSet_Ioo fun _ _ => (ind_box _ _).2
    rwa [setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel] at he

namespace SequenceData
variable (c : SequenceData f g l δ M) (hq : lowerCut g < σ l)
include c hq

lemma cost : Conv (band g) (fun n => (M n).w g) (total g l) :=
  (c.inc (S:=band g) (fun _ hx => hx.2.trans hq)).row

lemma w₁ : Conv (band g) (fun n => (M n).w₁ f g) (fees f g l) := by
  have he (n : ℕ) : (M n).w₁ f g =
      row (lowerCut (flipOuter g)) (lowerCut g) ((paid f g).indicator (M n).I₀) := by
    funext ξ
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z _
    by_cases h : t g+vm f < (z:ℝ) <;> simp [paid,h]
  simp_rw [he]
  exact ((c.inc (S:=band g) (fun _ hx => hx.2.trans hq)).indicator (paid_meas f g)).row

end SequenceData
#print axioms fees_box
#print axioms SequenceData.w₁
end ShellLimit

end Colouring.Continuum.Strip
