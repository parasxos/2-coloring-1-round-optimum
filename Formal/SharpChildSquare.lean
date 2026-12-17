module

public import SharpChildBalance

@[expose] public section


/-! W10. The central plateau lies inside the trial square modulo
null endpoints. The exact action formula cancels both exterior
baseline contributions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Balance
open Colouring.Continuum.Action Collapse
variable {f : Rule} {r w : I}

lemma flip_mass (hf : Measurable f) : volume.real (hiC (flipOuter f)) = volume.real (hiC f) := by
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  exact mp.measureReal_preimage (hiC_meas hf).nullMeasurableSet

lemma inside (ha : Alternating f) (hw : (w:ℝ)<plateauCut f)
    (hw' : (w:ℝ)<plateauCut (flipOuter f)) :
    ∀ᵐ p, p ∉ hiC f \ square w := by
  have mx : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  have my : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
  filter_upwards [mx.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    my.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hx hy
  intro hp
  apply hp.2
  exact ⟨lt_of_not_ge fun h => (plateau_before_cut ha
    ((show (p.1:ℝ) ≤ w from h).trans_lt hw) p.2 (lt_of_le_of_ne p.2.2.2 hy)).ne hp.1,
    lt_of_not_ge fun h => (plateau_before_cut (flipOuter_alt ha)
    ((show (p.2:ℝ) ≤ w from h).trans_lt hw') p.1 (lt_of_le_of_ne p.1.2.2 hx)).ne hp.1⟩

lemma cleared (hf : Measurable f) (ha : Alternating f) (r:I) (hw : (w:ℝ)<plateauCut f)
    (hw' : (w:ℝ)<plateauCut (flipOuter f)) :
    Tree.actionScore (1-(r:ℝ)) f (testTop (Tree.top f) w) =
    outer (1-(r:ℝ)) (hiL f ∪ square w) (Y f) + outer (1-(r:ℝ)) (hiR f ∪ square w) (n f) := by
  have he := action_formula hf (1-(r:ℝ)) (testTop (Tree.top f) w)
    ((hiL_meas hf).union (square_meas w)) ((hiC_meas hf).diff (square_meas w))
    ((hiR_meas hf).union (square_meas w))
    (by intro x y; simp [testTop,lastL ha,square]; tauto)
    (by intro x y; simp [testTop,lastC ha,square]; grind)
    (by intro x y; simp [testTop,lastR ha,square]; tauto)
  have hc : ∀ F : Pair → ℝ, (∫ p, one (hiC f \ square w) p * F p) = 0 := by
    intro F
    apply integral_eq_zero_of_ae
    filter_upwards [inside ha hw hw'] with p hp
    simp [one,hp]
  have hi : (∫ p, one (hiC f \ square w) p) = 0 := by simpa using hc 1
  rw [he,Action.inner,hi,hc,hc,mul_zero,sub_zero,sub_zero,add_zero]

lemma both (hf : Measurable f) (ha : Alternating f) (hw : (w:ℝ)<plateauCut f)
    (hw' : (w:ℝ)<plateauCut (flipOuter f))
    (h : Tree.actionScore (1-(r:ℝ)) f (testTop (Tree.top f) w) ≤
      Tree.actionScore (1-(r:ℝ)) f (Tree.top f)) :
    (2*(1-(w:ℝ))-(1-(r:ℝ)))*volume.real (hiC f) ≤
      charge (flipOuter f) r w + charge f r w := by
  refine le_trans ?_ (add_le_add (gain_le (flipOuter_meas hf) (flipOuter_alt ha) r hw')
    (gain_le hf ha r hw))
  rw [cleared hf ha r hw hw',action_formula hf _ _ (hiL_meas hf) (hiC_meas hf)
    (hiR_meas hf) (lastL ha) (lastC ha) (lastR ha),Action.inner,integral_indicator_one (hiC_meas hf)] at h
  have hs (g : Pair → ℝ) : (∫ p, g p) = ∫ p : Pair, g p.swap :=
    (integral_prod_swap (μ := (volume : Measure I)) (ν := volume) _).symm
  have h₁ : outer (1-(r:ℝ)) (hiR (flipOuter f)) (n (flipOuter f)) =
      outer (1-(r:ℝ)) (hiL f) (Tree.outgoing (event f)) := by
    rw [outer,outer,hs (one (hiR (flipOuter f))),
      hs (fun p => one (hiR (flipOuter f)) p * n (flipOuter f) p)]
    rfl
  have h₂ : outer (1-(r:ℝ)) (hiR (flipOuter f) ∪ square w) (n (flipOuter f)) =
      outer (1-(r:ℝ)) (hiL f ∪ square w) (Y f) := by
    have hu : ∀ p : Pair, one (hiR (flipOuter f) ∪ square w) p.swap =
        one (hiL f ∪ square w) p := by
      intro p
      have he : p.swap ∈ hiR (flipOuter f) ∪ square w ↔ p ∈ hiL f ∪ square w := by
        simp [square,hiL,and_comm]
      by_cases hp : p ∈ hiL f ∪ square w
      · rw [one,indicator_of_mem (he.mpr hp),one,indicator_of_mem hp]; rfl
      rw [one,indicator_of_notMem (mt he.mp hp),one,indicator_of_notMem hp]
    rw [outer,outer,hs (one (hiR (flipOuter f) ∪ square w)),
      hs (fun p => one (hiR (flipOuter f) ∪ square w) p * n (flipOuter f) p)]
    simp_rw [hu]
    rfl
  have h₃ : (∫ p, one (hiC (flipOuter f)) p * col (hiR (flipOuter f)) p.1) =
      ∫ p, one (hiC f) p * row (hiL f) p.2 := by rw [hs]; rfl
  rw [gain,gain,h₁,h₂,h₃,flip_mass hf]
  linarith only [h]

#print axioms both
end Colouring.Continuum.WeightedLayer.Balance
