module

public import DeleteTrial
public import DeleteLaw
public import StrictChild
public import StrictEqualRoot

@[expose] public section


/-! E01 to E03 by pair deletion. This does not assume a null upper
plateau, any restrictions on the two areas or a prescribed high child. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree ZPlateau Removal
variable {f : Rule}

lemma Selected.euler (h : Selected f) :
    3*M (event f) - 4*J (event f) = 1+j f := by
  change 3*mean f-4*J (event f) = _
  rw [j,agreement_event h.meas]
  ring

lemma Selected.parent (h : Selected f) {s : I} (hs : 2*(s:ℝ) < 1) :
    Sharp.binary gamma (1-2*(s:ℝ)) - completedIidOptimum (volume : Measure I) ≤
      2*((s:ℝ)*j f + (s:ℝ)^2 - (s:ℝ)^3 + (s:ℝ)^4 -
        (∫ p in block s, Removal.payoff f 1 p) + P₂ f s) := by
  have hp := no_peak_of h.alt (h.response.mono (fun _ hx => hx.mp)) (s:=s) (by linarith)
  have he := pair_deletion h.meas h.best hp
  dsimp only at he
  rw [one_mul,one_mul,mul_one,h.euler] at he
  have hv := child_bound h.meas hs
  have hr : completedIidOptimum (volume : Measure I) = 1 - 2*M (event f) + 2*J (event f) :=
    h.score.symm.trans (agreement_event h.meas)
  dsimp only at hv
  linarith only [hv,he,hr]

lemma Selected.comparison (h : Selected f) (ht : t f = q f) :
    Sharp.binary gamma (1-2*q f) - completedIidOptimum (volume : Measure I) ≤
      4*area f*area (flipOuter f) + 2*q f*penalty f 1 := by
  have hq := (h.equal_range ht).2.1
  have hp := h.parent (s := lowerCut f) (show 2*q f < 1 by linarith)
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.min.1 g hg.nullMeasurable
  have he := payoff_bound h.meas h.alt ho (lowerCut f)
  have hf := total_at_cut (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  rw [show lowerCut (flipOuter f) = lowerCut f from Subtype.ext ht] at hf
  rw [hf,total_at_cut h.meas h.alt h.min] at he
  have hb := h.area_identity
  rw [scale,ht,Selected.equal_room ht] at hb
  have hd := P₂_bound h ht
  unfold q at hb ⊢
  linarith only [congrArg (fun x : ℝ => (lowerCut f:ℝ)*x) hb,hp,he,hd]

private lemma estimate {w k A B L : ℝ} (hw : 0 < w) (hk : 0 < k)
    (he : k = 1-2*w) (hp : L*k^2 ≤ A*B) :
    4*A*B+2*w*L ≤ (1+(w/k)/2+(w/k)^2)*(A+B)^2 := by
  have hc : 1+(w/k)/2+(w/k)^2 = 1+w/(2*k^2) := by
    field_simp
    rw [he]
    ring
  rw [hc]
  have hl := mul_le_mul_of_nonneg_right (show 4*A*B ≤ (A+B)^2 by nlinarith [sq_nonneg (A-B)])
    (show 0 ≤ 1+w/(2*k^2) by positivity)
  rw [mul_comm (1+_)]
  apply le_trans _ hl
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp hw.le]

theorem Selected.equal_loss (h : Selected f) (ht : t f = q f) :
    Sharp.binary gamma (1-2*q f) - completedIidOptimum (volume : Measure I) ≤
      (1+(q f/u f)/2+(q f/u f)^2)*(area f+area (flipOuter f))^2 :=
  (h.comparison ht).trans (estimate (qpos h) (upos h) (Selected.equal_room ht) h.penalty_product)

theorem Selected.equal_binary {k : ℝ} (h : Selected f) (ht : t f = q f)
    (hk : Sharp.BinaryMinimum gamma k) :
    q f = (1-k)/2 ∧ H f = 0 ∧ (∀ᵐ p : T, BinaryAt f (lowerCut f) p) ∧
      completedIidOptimum (volume : Measure I) = Sharp.binary gamma k := by
  obtain ⟨hw,hl,hr,he,hp⟩ := h.equal_rigidity ht hk (h.equal_loss ht)
  exact ⟨hw,he,h.forced_binary ht hl hr,hp⟩

end Colouring.Continuum
#print axioms Colouring.Continuum.Selected.parent
#print axioms Colouring.Continuum.Selected.equal_loss
#print axioms Colouring.Continuum.Selected.equal_binary
