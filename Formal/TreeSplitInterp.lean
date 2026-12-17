module

public import TreeSplitMark

@[expose] public section


/-! A09. Symmetric quartic interpolation extracts the ordinary clone
identity at a bounded mark from four finite evaluations. No positivity
of the extrapolated weights is required. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

open Collapse (linear₄ blinear₄)

private lemma four (w : I → ℝ) (p : Tree.Quad) :
    8*(power₄ (weight w 1) p-power₄ (weight w (-1)) p)-
      (power₄ (weight w 2) p-power₄ (weight w (-2)) p) = 12*linear₄ w p := by
  unfold power₄ weight linear₄ Collapse.linear₃
  ring

lemma interp (hh : Measurable h) (ho : Best 1 (event h)) (hw : Bounded w) :
    8*(value h (weight w 1)-value h (weight w (-1)))-
      (value h (weight w 2)-value h (weight w (-2))) =
      12*(∫ p, linear₄ w p)*value h 1 := by
  have he := Collapse.first_order hh ho hw
  have hi := ((blinear₄ hw).mul (Collapse.bpayoff hh 1)).int
  have hj := (blinear₄ hw).int.mul_const (value h 1)
  have h₀ : ∫ p, linear₄ w p*payoff 1 (event h) p + linear₄ w p*value h 1 =
      (∫ p, linear₄ w p)*value h 1 := by
    rw [integral_add hi hj,he,zero_add,integral_mul_const]
  rw [mul_assoc,← h₀,← integral_const_mul]
  let F := fun c p => power₄ (weight w c) p*(bits h p.2-Collapse.coll h p)
  have hF (c : ℝ) : Integrable (F c) volume := (bval hh (bweight hw c)).int
  change 8*((∫ p, F 1 p)-∫ p, F (-1) p)-((∫ p, F 2 p)-∫ p, F (-2) p) = _
  erw [← integral_sub (hF 1) (hF (-1)),← integral_const_mul,
    ← integral_sub (hF 2) (hF (-2)),← integral_sub (((hF 1).sub (hF (-1))).const_mul _)
      ((hF 2).sub (hF (-2)))]
  apply integral_congr_ae
  filter_upwards with p
  rw [Collapse.centered hh,plain hh]
  simp only [Pi.sub_apply,F]
  linear_combination (bits h p.2-Collapse.coll h p) * four w p

lemma unequal (a : Endpoint f g e X s m) (hd : σ (firstLow f) ≤ d) (hr : d < r)
    (hh : Measurable h) (hk : Measurable k) (ho : Optimal 0 h ∨ Optimal 0 k)
    {C : ℝ} (hp : 0 < C) (he : ∀ c : ℝ, value k (weight (mark g) c)-value h (weight (mark g) c) =
      C*adjust g r d (weight (mark g) c)) : value k 1 ≠ value h 1 := by
  intro hv
  have h₀ : adjust g r d 1 = 0 := by
    have hc := he 0
    rw [show weight (mark g) 0 = 1 from funext (fun z => by simp [weight]),hv,sub_self] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hp.ne'
  have hu : subarea g-u f*(q f-t f)-area (flipOuter f) < 0 := by
    rw [adjust_one a hd hr.le] at h₀
    linarith only [subarea_le a,h₀,mul_pos (upos a.active.sel)
      (sub_pos.mpr (show (d:ℝ)<r from hr))]
  have hh' : 1*M (event k)-J (event k) = 1*M (event h)-J (event h) := by
    rw [plain hk,plain hh] at hv
    simpa only [one_mul] using hv
  have hb : Best 1 (event k) ∧ Best 1 (event h) := by
    rcases ho with h|h
    · exact ⟨fun _ hS => (best hh h _ hS).trans_eq hh'.symm,best hh h⟩
    exact ⟨best hk h,fun _ hS => (best hk h _ hS).trans_eq hh'⟩
  have hk' := interp hk hb.1 (bmark g)
  rw [hv] at hk'
  simp_rw [adjust_mark a hd hr.le,h₀,zero_add] at he
  linarith only [interp hh hb.2 (bmark g),hk',he 1,he (-1),he 2,he (-2),mul_neg_of_pos_of_neg hp hu]

#print axioms unequal
end Colouring.Continuum.Strip.Split
