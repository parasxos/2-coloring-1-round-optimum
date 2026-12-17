module

public import SharpStripFull

@[expose] public section


/-! A07 and A08. The strict shell comparison at a measured prefix
forces a positive missing region and the clean triangular tail. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Shell
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y z : I} {p : Blocks} {w₀ w₁ : I → ℝ}
  (d : Shell f g l w₀ w₁) (a : Endpoint f g e X s m) (b : Prefix f g h l p)
include d a b

private lemma kg_bounds (hr : Frame (t g-l) (u g) (q g-t g) (rm f) (vm f)) :
    KGain g l (w₀+w₁) ≤ rows g l*slope (L g l) (u g) (cols g l)*dM g l+
      (rm f+vm f)*dM g l + (L g l-rows g l)*(∫ ξ in band g, w₁ ξ) ∧
    KGain g l (w₀+w₁) ≤ rows g l*slope (L g l) (u g) (cols g l)*dM g l+
      (rm f+vm f)*dM g l +
      (q g-t g)*max (q g-t g-(u g-rows g l)) 0/(t g-l)*dM g l := by
  have hg := a.flat.meas
  have hc := (child_gap a b).1
  constructor
  · have hh : (∫ z in F g l, paidExcess g w₀ w₁ z) ≤ ∫ ξ in band g, w₁ ξ :=
      (setIntegral_mono_set (s := F g l) d.p_bd.int.integrableOn (Eventually.of_forall d.pp)
        (Eventually.of_forall fun _ h => h.1)).trans_eq (d.paid_total a b)
    have h₀ (y : I) (hy : y ∈ J g l) : min 1 (M g l y/(t g-l)) ≤ unpaid g l y := by
      rw [unpaid_eq hy]
      split
      next he => rw [M,he,sub_self,zero_div]; exact min_le_right _ _
      exact min_le_left _ _
    have he := d.retention a b hr (unpaid_bd hg l) h₀ hh
    rw [unpaid_mass hg hc.le] at he
    linarith only [he]
  have hx : Bounded (fun y => M g l y/(t g-l)) := by
    simp only [div_eq_mul_inv]
    exact (M_bd hg l).mul (Bounded.const _)
  have he := d.retention a b hr hx (fun _ _ => min_le_right _ _) (d.paid_short a b)
  rw [integral_div] at he
  refine he.trans_eq ?_
  change _+_*(dM g l/(t g-l))=_
  ring

theorem conclusion {k : ℝ} (hk : Sharp.BinaryMinimum gamma k) (hB : 0 < area (flipOuter f))
    (hd : 0.003 < q f-t f) (hl : (l:ℝ)<0.303*t f) : Tail g (rm f) l := by
  have hr := window_g a b hB hl
  have hp := d.short_rows a b hr hk hd hl
  have hm := missing_pos a.flat.meas (child_gap a b).1.le
    (hp.trans (by rw [L_eq]; exact lt_add_of_pos_right _ hr.ap))
  obtain ⟨hl₁,hl₂⟩ := d.kg_bounds a b hr
  have hi := incoming_gain a b
  rw [L_eq] at hl₁ hl₂ hi
  have hv := hr.obstruction (show 0 ≤ rows g l from measureReal_nonneg)
    hp (show 0 ≤ cols g l from measureReal_nonneg) hm.le d.profit hi
    (loss_partial a b (sub_pos.mp hr.ap) hp) hl₁ hl₂
  exact tail a b hB hl hm hv.1 hv.2

#print axioms conclusion
end Colouring.Continuum.Strip.Shell
