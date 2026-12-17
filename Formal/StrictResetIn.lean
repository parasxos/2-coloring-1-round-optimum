module

public import StrictResetCap
public import TreeStripPin

@[expose] public section


/-! A09. Incoming degree bounds below each of the two relevant
trace levels. These bounds survive simultaneous replacements. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
variable {f g h : Rule} {e X s m l : I} {p : Blocks}

lemma ae_before {P : T→Prop} (h : ∀ᵐ v:T, P v) :
    ∀ᵐ v:Pair, ∀ᵐ x:I, P (x,v.1,v.2) := by
  have mp : MeasurePreserving (Prod.swap:Pair × I → T) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma ae_after {P : T→Prop} (h : ∀ᵐ v:T, P v) :
    ∀ᵐ v:Pair, ∀ᵐ x:I, P (v.1,v.2,x) := by
  have mp : MeasurePreserving (fun v:Pair × I => (v.1.1,v.1.2,v.2)) volume volume :=
    volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma ae_rev {P : Pair→Prop} (h : ∀ᵐ v:Pair, P v) :
    ∀ᵐ y:I, ∀ᵐ x:I, P (x,y) := by
  have mp : MeasurePreserving (Prod.swap:Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma ae_fwd {P : Pair→Prop} (h : ∀ᵐ v:Pair, P v) :
    ∀ᵐ x:I, ∀ᵐ y:I, P (x,y) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

private lemma incoming_cap {r : I} {d : ℝ} (hr : r ≤ lowerCut g)
    (hu : ∀ᵐ x, x<r → (upperTrace g x:ℝ) ≤ d) :
    ∀ᵐ v:Pair, d<(v.1:ℝ) → N h v.1 v.2 ≤ 1-(r:ℝ) := by
  filter_upwards [ae_before b.idle,measurePreserving_snd.quasiMeasurePreserving.ae
    (volume.ae_ne (1:I))] with v hv hn hd
  have e : {x | h (x,v) = true} ≤ᵐ[volume] Ioi r := by
    filter_upwards [hv,hu,volume.ae_ne r] with x hx hx' h₀ he
    rcases lt_or_gt_of_ne h₀ with h'|h'
    · have h₁ : g (x,v) = true := (hx (Or.inl (fun w => (h'.trans_le hr).not_gt w.1))).symm.trans he
      have hh : v.1 ≤ upperTrace g x :=
        (threshold_of_bit a.flat.alt h₁).trans
          (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2 hn))
      exact (hd.not_ge (le_trans hh (hx' h'))).elim
    exact h'
  have he := len_ae e
  rwa [measureReal_def volume (Ioi r),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)] at he

theorem in_clean :
    ∀ᵐ v:Pair, q g+0.008<(v.1:ℝ) → N h v.1 v.2 ≤ 1-t g := by
  refine b.incoming_cap a a.term.sel.orient ?_
  filter_upwards [a.trace] with x hx hl
  rw [hx,a.q_eq]
  rw [a.right] at hl
  have he : (upperTrace f x:ℝ)-q f ≤ rm f := R_upper f hl
  linarith only [he,(lt_min_iff.mp a.left_limits).1,vm_nonneg a.active.sel]

theorem in_first :
    ∀ᵐ v:Pair, lowerCut g<v.1 → N h v.1 v.2 ≤ 1-(firstLow f:ℝ) := by
  refine b.incoming_cap a (d:=q g) a.firstLow_term.leL ?_
  filter_upwards [a.firstLow_term.flat] with x hx hl
  rw [hx hl]
  exact le_rfl

omit a in
theorem force :
    ∀ᵐ v:Pair, ∀ᵐ x:I, (N h x v.1 + D h v.1 v.2 < 1 → h (x,v)=true) ∧
      (h (x,v)=true → N h x v.1 + D h v.1 v.2 ≤ 1) := by
  filter_upwards [ae_before (weak_response b.meas b.opt)] with v hv
  filter_upwards [hv] with x hx
  simp only [zero_div,sub_zero] at hx
  exact ⟨fun h' => by
    by_contra hn
    exact h'.not_ge (hx.2 (Bool.eq_false_iff.mpr hn)),hx.1⟩

end Prefix
#print axioms Prefix.in_clean
end Colouring.Continuum.Strip
