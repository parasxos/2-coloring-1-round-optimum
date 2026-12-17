module

public import EndsPlacement

@[expose] public section


/-! P14. Delete equal endpoint masses. The linear part vanishes by
optimality and the exact sum over three marks supplies the cubic
and quartic corrections to the quadratic bound. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Ends Colouring.Tree ZPlateau
variable {f : Rule} {s m : I}

theorem Ends.Pins.deletion (h : Pins f s m) :
    Tree.quadratic 1 (event f) (mark s) ≤ (-4*(s:ℝ)^3+2*(s:ℝ)^4)*(j f+H f) := by
  have hf := h.sel.meas
  have he := event_meas hf
  have hs := h.sm.trans h.ms
  let g := mark s
  have mg : Measurable g := (mark_bd s).meas
  have hg (x : I) : |g x| ≤ 1 := by
    unfold g
    rcases mark_cases hs x with e|e <;> rw [e] <;> norm_num
  have hv := (h.sel.best.variations he mg hg).1
  let w := fun x => 1-g x
  have mw : Measurable w := measurable_const.sub mg
  have hw (x : I) : w x ∈ Icc (0:ℝ) 1 := by
    unfold w g
    rcases mark_cases hs x with e|e <;> rw [e] <;> norm_num
  have hp := h.sel.best.weighted he mw (fun x => (hw x).1) (fun x => (hw x).2)
  have hw' : Measurable (fun p => power₄ w p * payoff 1 (event f) p) := by
    apply Measurable.mul _ (payoff_meas he 1)
    exact (mw.comp measurable_fst).mul ((mw.comp measurable_snd.fst).mul
      ((mw.comp measurable_snd.snd.fst).mul (mw.comp measurable_snd.snd.snd)))
  have H₀ := integral_map order4_pres.aemeasurable hw'.aestronglyMeasurable
  rw [order4_pres.map_eq] at H₀
  rw [H₀] at hp
  have i₀ := field_int he 1
  have n₁ : ∀ᵐ x, ‖oneSlot g x‖ ≤ 4 := by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    unfold oneSlot
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hg (x 0)),abs_le.mp (hg (x 1)),
      abs_le.mp (hg (x 2)),abs_le.mp (hg (x 3))]
  have hc (j : Fin 4) : Measurable (fun x : Q => g (x j)) := mg.comp (measurable_pi_apply j)
  have hc' : Measurable (oneSlot g) := (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have i₁ := i₀.bdd_mul hc'.aestronglyMeasurable n₁
  have i₂ := quadratic_int 1 he (show Direction g from ⟨mg,1,hg⟩)
  have i₃ := (((joint_int s hf (r:=id) measurable_id).add (joint_int s hf mp₁.measurable)).add
    (joint_int s hf back₂.measurable)).add (joint_int s hf back₃.measurable)
  have hx : (fun x => power₄ w (order4 x)*payoff 1 (event f) (order4 x)) =
      (fun x => field 1 (event f) x - oneSlot g x * field 1 (event f) x +
        twoSlots g x * field 1 (event f) x -
        (joint s f id x + joint s f move₁ x + joint s f undo₂ x + joint s f undo₃ x)) := by
    funext x
    simp only [joint,pack,move₁,undo₂,undo₃,id_eq,oneSlot,twoSlots,field,power₄,w,g,order4]
    ring
  rw [hx] at hp
  erw [integral_sub ((i₀.sub i₁).add i₂) i₃,integral_add (i₀.sub i₁) i₂,integral_sub i₀ i₁,
    field_zero he 1,hv,h.remainder,sub_self,zero_add] at hp
  exact sub_nonpos.mp hp

theorem deletion_bound (a : Selected f) (ht : TradeTable f s m) (hs : s ≤ σ m)
    (hl : lowerCut f ≤ m) (hl' : lowerCut (flipOuter f) ≤ m)
    (hL : upperCut f ≤ (m:ℝ)) (hM : upperCut (flipOuter f) ≤ (m:ℝ))
    (hs' : s ≤ lowerCut (flipOuter f)) (_hqt : t f < q f) :
    Tree.quadratic 1 (event f) (fun x => (Iio s).indicator (1 : I→ℝ) x +
      (Ioi (σ s)).indicator (1 : I→ℝ) x) ≤ (-4*(s:ℝ)^3+2*(s:ℝ)^4)*(j f+H f) :=
  (show Pins f s m from ⟨a,ht,hs,hl,hl',hL,hM,hs'⟩).deletion

#print axioms deletion_bound
end Colouring.Continuum
