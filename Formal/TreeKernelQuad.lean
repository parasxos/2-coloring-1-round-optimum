module

public import TreeKernelOuter
public import TreeKernelFold
public import Matched

@[expose] public section


/-! Exact quadratic contraction of simultaneous endpoint deletion. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f g : Rule} {e X s m : I}
namespace Hessian

lemma mixed_F (hi : Initial f s) (a : Terminal f m) (ht : t f < q f) :
    ∀ᵐ p : P, m < p.1 → p.2 < s →
      F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2 = 4+KI f := by
  have hm : MeasurableSet {p : I × I | m < p.1 → p.2 < s →
      F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2 = 4+KI f} := by
    have hm₁ : Measurable (fun p : I × I => F₂ f p.2 p.1 + F₂ f p.1 p.2 + 2*m₁ f p.2) :=
      (((F₂_bd a.sel.meas).meas.comp measurable_swap).add (F₂_bd a.sel.meas).meas).add
        (measurable_const.mul ((m₁_bd a.sel.meas).meas.comp measurable_snd))
    exact (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_snd measurable_const).imp
        (measurableSet_eq_fun hm₁ measurable_const))
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [regular_high a] with y hy
  by_cases hn : m < y
  · exact ((hy hn).1.mix_low (hy hn).2 hi ht).mono fun _ he _ => he
  exact Eventually.of_forall fun _ h' => (hn h').elim

lemma folded_kernel (hi : Initial f s) (a : Terminal f m) (h : TradeTable f s m)
    (ht : t f < q f) (hu : upperCut f < upperCut (flipOuter f)) (hs : s ≤ σ m) :
    ∀ᵐ p : P, p.1 < s → p.2 < s →
      kernel f p.1 p.2 + kernel f (flipA p).1 (flipA p).2 +
      kernel f (flipB p).1 (flipB p).2 + kernel f (flipAB p).1 (flipAB p).2 =
        2*(1-q f*t f+4+KI f+terminalCost f-24*value f) := by
  have hl := low_pair_F hi h
  have hh := high_F a h ht hu
  have hm := mixed_F hi a ht
  have ms : MeasurePreserving (Prod.swap : P → P) volume volume := Measure.measurePreserving_swap
  have hh' := flipAB_pres.quasiMeasurePreserving.ae hh
  filter_upwards [hl,ms.quasiMeasurePreserving.ae hl,hh',ms.quasiMeasurePreserving.ae hh',
    flipA_pres.quasiMeasurePreserving.ae hm,ms.quasiMeasurePreserving.ae
      (flipA_pres.quasiMeasurePreserving.ae hm)] with p l₁ l₂ h₁ h₂ m₁' m₂'
  intro hx hy
  have high {x : I} (hx : x < s) : m < σ x := by
    simpa using unitInterval.symm_lt_symm.mpr (hx.trans_le hs)
  dsimp only [kernel,flipA,flipB,flipAB]
  specialize l₁ hx hy
  specialize l₂ hy hx
  specialize h₁ (high hx) (high hy)
  specialize h₂ (high hy) (high hx)
  specialize m₁' (high hx) hy
  specialize m₂' (high hy) hx
  dsimp only [flipA,flipAB,Prod.swap] at l₂ h₁ h₂ m₁' m₂'
  linear_combination l₁+l₂+h₁+h₂+m₁'+m₂'

lemma value_link (hf : Measurable f) : 8*value f = 3+(j f+H f) := by
  rw [value,j,H,agreement_event hf,show mean f = Tree.M (event f) from rfl]
  ring

end Hessian
open Hessian

namespace EndTrial
variable (a : EndTrial f g e X s m)
include a

lemma lt_q : t g < q g := by rw [a.t_eq,a.q_eq]; exact a.active.proj.less
lemma lt_M : upperCut g < upperCut (flipOuter g) := by
  rw [a.upper,a.upperDual]
  have hu := upos a.active.sel
  linarith only [a.active.Xlow,a.active.Xgap,hu]

lemma end_cost :
    1-q g*t g+4+KI g+terminalCost g-24*value g = endGain f-3*(j f+H f) := by
  have he := a.active.proj.contraction a.active.sel
  have hv := value_link a.term.sel.meas
  rw [a.kappa] at hv
  rw [terminalCost,a.q_eq,a.t_eq,a.ki_eq,a.kh_eq,a.extra,a.extraDual,a.a_eq,a.b_eq,endGain]
  linear_combination he - 3*hv

theorem quadratic :
    Tree.quadratic 1 (event g) (endWeight s) = (s:ℝ)^2 * (endGain f - 3*(j f+H f)) := by
  have hm := kernel_quad a.term.sel.meas (end_dir s)
  rw [fold_square s (kernel_bd a.term.sel.meas)
    (folded_kernel a.init a.term a.table a.lt_q a.lt_M a.sm),a.end_cost] at hm
  linarith only [hm]

theorem bound :
    1 ≤ (t f+bCut f)*(3-4*(s:ℝ)+2*(s:ℝ)^2) := by
  have hM : upperCut (flipOuter g) ≤ (m:ℝ) := a.upperDual.trans_le a.active.above
  have hL := a.lt_M.le.trans hM
  have ht := a.lt_q
  have hl : lowerCut g ≤ m := (upper_cut_ge a.term.sel.meas a.term.sel.alt a.term.sel.min).trans hL
  have hl' : lowerCut (flipOuter g) ≤ m := (show lowerCut (flipOuter g) < lowerCut g from ht).le.trans hl
  have hd := deletion_bound a.term.sel a.table a.sm hl hl' hL hM a.init.low ht
  change Tree.quadratic 1 (event g) (endWeight s) ≤ _ at hd
  rw [a.quadratic,a.kappa] at hd
  have he : endGain f ≤ (3-4*(s:ℝ)+2*(s:ℝ)^2)*(j f+H f) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show (0:ℝ)<s from a.init.pos))
    linarith only [hd]
  have hk := (a.active.proj.budgets a.active.sel).kv
  have hp := mul_le_mul_of_nonneg_left he
    (add_pos (tpos a.active.sel) a.active.bpos).le
  have hq : j f+H f ≤ (t f+bCut f)*endGain f := a.active.proj.total_tail
  apply le_of_mul_le_mul_right _ (show 0<j f+H f from by linarith only [hk])
  linarith only [hp,hq]

#print axioms quadratic
#print axioms bound
end EndTrial
end Colouring.Continuum
