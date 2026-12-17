module

public import TreeAreaBounds
public import SharpEndpoint

@[expose] public section


/-!
S06. If both low areas vanish and the cuts coincide, the mixed
triples of a contact rule are forced. Its high cube remains free.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

theorem Onset.balance (a : Onset τ f) :
    Sharp.BottomBalance (1-τ) (lowerCut f:ℝ) (lowerCut (flipOuter f):ℝ)
      (area f) (area (flipOuter f)) (penalty f τ) := by
  obtain ⟨hl,hr,_,h₁,h₂,_⟩ := a.penalty_bounds
  exact ⟨a.cuts.2.2.1,a.cuts.2.2.2.1,hl,hr,h₁,h₂,a.bottom_eq⟩

private lemma flat (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hw : ∀ i, 0 ≤ width f i) (hz : area f = 0) :
    ∀ᵐ i : I, i < lowerCut f →
      wL f i = 1-(lowerCut f:ℝ) ∧ upperTrace f i = lowerCut f := by
  have he := (integral_eq_zero_iff_of_nonneg (show 0 ≤ width f from hw)
    (show Integrable (width f) (volume.restrict (Iio (lowerCut f))) from
      (width_int hf ha).integrableOn)).mp hz
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at he
  filter_upwards [he,bottom_inversion ha ht hu hb hr] with i hi hi'
  intro h
  have h₁ : 1 - (lowerCut f:ℝ) - wL f i = 0 := hi h
  have h₂ : 1 - (upperTrace f i:ℝ) = wL f i := hi' h
  exact ⟨by linarith,Subtype.ext (by linarith)⟩

private lemma mixed_bit (hf : Measurable f) (ha : Alternating f)
    {x i y : I} (hx : 0 < x) (hy : 1-(y:ℝ) < wL f i) : f (x,i,y) = true := by
  by_contra h
  have hs : {z | (i,z) ∈ leftLow f} ⊆ Ioi y :=
    fun z hz => lt_of_not_ge (fun he => h (Bool.le_iff_imp.mp (ha le_rfl le_rfl he) (hz.2 x hx)))
  have hc : MeasurableSet {z | (i,z) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  have he := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi y), unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2),← integral_indicator_one hc] at he
  exact hy.not_ge he

def BinaryAt (f : Rule) (q : I) (p : T) : Prop :=
  f p = true ↔
    (q ≤ p.1 ∧ q ≤ p.2.1 ∧ q ≤ p.2.2 ∧ f p = true) ∨
    (p.2.1 < q ∧ (q ≤ p.1 ∨ q ≤ p.2.2))

private lemma good (q : I) :
    ∀ᵐ i : I, 0 < i ∧ i < 1 ∧ i ≠ q := by
  filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I),volume.ae_ne q] with i h h' hq
  exact ⟨lt_of_le_of_ne (show (0:I) ≤ i from i.2.1) h.symm,
    lt_of_le_of_ne (show i ≤ (1:I) from i.2.2) h',hq⟩

theorem Onset.forced_binary (a : Onset τ f) (he : lowerCut (flipOuter f) = lowerCut f)
    (hz : area f = 0) (hz' : area (flipOuter f) = 0) :
    ∀ᵐ p : T, BinaryAt f (lowerCut f) p := by
  obtain ⟨_,_,_,_,hs,hb,hb'⟩ := a.cuts
  have hr := (contact_response a.meas a.pos a.contact).2.2
  have hl := flat a.meas a.alt a.pos a.lt hb hr a.widths.1 hz
  have hv := flat (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.pos a.lt
    (fun x y h h' => hb' y x h' h) (flipOuter_strict hr) a.widths.2.1 hz'
  rw [he] at hv hs
  let q := lowerCut f
  have hx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have hi : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have hy : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have hp : MeasurePreserving (fun p : T => (p.1,p.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [hx.quasiMeasurePreserving.tendsto_ae.eventually (good q),
    hi.quasiMeasurePreserving.tendsto_ae.eventually (good q),
    hy.quasiMeasurePreserving.tendsto_ae.eventually (good q),
    hx.quasiMeasurePreserving.tendsto_ae.eventually hl,
    hx.quasiMeasurePreserving.tendsto_ae.eventually hv,
    hy.quasiMeasurePreserving.tendsto_ae.eventually hl,
    hi.quasiMeasurePreserving.tendsto_ae.eventually hl,
    hi.quasiMeasurePreserving.tendsto_ae.eventually hv,
    hy.quasiMeasurePreserving.tendsto_ae.eventually hv,
    hp.quasiMeasurePreserving.tendsto_ae.eventually (low_sign a.meas a.alt a.response)]
      with p gx gi gy hlx hvx hly hli hvi hvy hsign
  rcases p with ⟨x,i,y⟩
  change 0 < x ∧ x < 1 ∧ x ≠ q at gx
  change 0 < i ∧ i < 1 ∧ i ≠ q at gi
  change 0 < y ∧ y < 1 ∧ y ≠ q at gy
  have hlow (h1 : x < q) (h2 : y < q) : f (x,i,y) ≠ true := by
    intro h
    have hc : wL f y + wL (flipOuter f) x < τ := hsign.mp (threshold_pos a.alt gi.1 h)
    -- The left mass uses y and the right mass uses x.
    have hy' : wL f y = 1 - (lowerCut f:ℝ) := (hly h2).1
    have hx' : wL (flipOuter f) x = 1 - (lowerCut f:ℝ) := (hvx h1).1
    linarith only [a.lt,hc,hy',hx',hs]
  have hhigh (h : f (x,i,y) = true) (h' : q ≤ i) : q ≤ x ∧ q ≤ y := by
    have hq := lt_of_le_of_ne h' gi.2.2.symm
    constructor
    · by_contra! h1
      exact hq.not_ge ((threshold_of_bit a.alt h).trans
        ((threshold_le_upperTrace f x gy.2.1).trans_eq (hlx h1).2))
    · by_contra! h2
      exact hq.not_ge ((threshold_of_bit (flipOuter_alt a.alt)
        (show flipOuter f (y,i,x) = true from h)).trans
        ((threshold_le_upperTrace _ _ gx.2.1).trans_eq (hvy h2).2))
  change f (x,i,y) = true ↔ (q ≤ x ∧ q ≤ i ∧ q ≤ y ∧ f (x,i,y) = true) ∨
    (i < q ∧ (q ≤ x ∨ q ≤ y))
  constructor
  · intro h
    rcases lt_or_ge i q with hi|hi
    · by_cases hx' : q ≤ x
      · exact Or.inr ⟨hi,Or.inl hx'⟩
      exact Or.inr ⟨hi,Or.inr (le_of_not_gt fun hy' => hlow (not_le.mp hx') hy' h)⟩
    exact Or.inl ⟨(hhigh h hi).1,hi,(hhigh h hi).2,h⟩
  · rintro (⟨_,_,_,h⟩|⟨hi,h|h⟩)
    · exact h
    · apply mixed_bit (flipOuter_meas a.meas) (flipOuter_alt a.alt) (i := i) (y := x) gy.1
      rw [(hvi hi).1]
      exact sub_lt_sub_left (show (lowerCut f:ℝ) < x from (show q < x from lt_of_le_of_ne h gx.2.2.symm)) _
    · apply mixed_bit a.meas a.alt gx.1
      rw [(hli hi).1]
      exact sub_lt_sub_left (show (lowerCut f:ℝ) < y from (show q < y from lt_of_le_of_ne h gy.2.2.symm)) _

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.balance
#print axioms Colouring.Continuum.Onset.forced_binary
