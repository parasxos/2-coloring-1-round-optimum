module

public import StrictBottomExterior

@[expose] public section

/-!
Z04. On the support of the upper positive part, flipping the tied zeros
does not change either inverse trace. This avoids classifying newly
created plateau cells.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma inDeg_lower (ha : Alternating f) {i x z : I} (hz : z < 1)
    (h : f (z,i,x) = true) : 1-(z:ℝ) ≤ (inDeg f (i,x):ℝ) := by
  have sub : Ioi z ⊆ {w : I | f (w,i,x) = true} :=
    fun w hw => Bool.le_iff_imp.mp (ha (le_of_lt hw) le_rfl le_rfl) h
  have q := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr z.2.2)] at q
  exact q

lemma outDeg_lower (ha : Alternating f) {i x z : I} (hz : z < 1)
    (h : f (i,x,z) = true) : 1-(z:ℝ) ≤ (outDeg f (i,x):ℝ) :=
  inDeg_lower (flipOuter_alt ha) hz h

lemma upper_inverse (hf : Measurable f) (ha : Alternating f) (x : I)
    {z : I} (hz : z < 1) :
    (inDeg f (x,z):ℝ) ≤ 1 - inverseD f x := by
  let S := {i : I | (outDeg f (i,x):ℝ) = 0}
  have m : MeasurableSet S := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const)) measurable_const
  have sub : {i : I | f (i,x,z) = true} ⊆ Sᶜ := by
    intro i hi he
    have e : (outDeg f (i,x):ℝ) = 0 := he
    linarith only [e,outDeg_lower ha hz hi,show (z:ℝ) < 1 from hz]
  have u := measureReal_mono (μ:=volume) sub
  rw [measureReal_compl m,probReal_univ] at u
  exact u

lemma all_centers (hf : Measurable f) (ha : Alternating f) {x y : I}
    (hxy : 1 < inverseD f x + inverseN f y) {z : I} (hz : z < 1) :
    flipTies f (x,z,y) = true := by
  have a : (inDeg f (x,z):ℝ) ≤ 1-inverseD f x := upper_inverse hf ha x hz
  have b : (outDeg f (z,y):ℝ) ≤ 1-inverseN f y :=
    upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) y hz
  have u : incident f (x,z,y) ≤ 1 := by
    change (inDeg f (x,z):ℝ) + outDeg f (z,y) ≤ 1
    linarith only [a,b,hxy]
  exact ite_eq_left u

lemma flip_forces_full {i x : I} (he : (outDeg f (i,x):ℝ) = 0) :
    (inDeg (flipTies f) (i,x):ℝ) = 1 := by
  have eq : {l : I | flipTies f (l,i,x) = true} = univ := by
    ext l
    have e : incident f (l,i,x) ≤ 1 := by
      change (inDeg f (l,i):ℝ) + outDeg f (i,x) ≤ 1
      rw [he,add_zero]
      exact (inDeg f (l,i)).2.2
    exact iff_of_true (ite_eq_left e) (mem_univ _)
  change volume.real {l : I | flipTies f (l,i,x) = true} = 1
  rw [eq,probReal_univ]

theorem flip_zero_pair (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, ((outDeg (flipTies f) p:ℝ) = 0 → (outDeg f p:ℝ) = 0) ∧
      (∀ y : I, y < 1 → 1 < inverseD f p.2 + inverseN f y →
        (outDeg f p:ℝ) = 0 → (outDeg (flipTies f) p:ℝ) = 0) := by
  have opt : Optimal 0 (flipTies f) := by
    intro w hw
    have e := h.1 w hw.nullMeasurable
    simp only [point,tilt,zero_mul,flip_score hf ha h] at e ⊢
    exact e
  have u := weak_response (flip_meas hf) opt
  have le : ∀ᵐ x : T, f x = true → flipTies f x = true :=
    (flip_bits hf ha h).mono fun _ e hf => e.mpr (Or.inl hf)
  have w : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have a := w.quasiMeasurePreserving.ae (u.and le)
  rw [Measure.volume_eq_prod] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a] with p hp
  constructor
  · intro hn
    have e : (outDeg f p:ℝ) ≤ outDeg (flipTies f) p :=
      len_ae (A:={z | f (p.1,p.2,z) = true}) (B:={z | flipTies f (p.1,p.2,z) = true})
        (hp.mono fun _ he => he.2)
    exact le_antisymm (e.trans_eq hn) (outDeg f p).2.1
  · intro y hy he hn
    have eq : ∀ᵐ z : I, flipTies f (p.1,p.2,z) ≠ true := by
      filter_upwards [hp,volume.ae_ne (1:I)] with z hz hz'
      intro hu
      have e : (inDeg (flipTies f) p:ℝ) + outDeg (flipTies f) (p.2,z) ≤ 1-0/2 := hz.1.1 hu
      have v := all_centers hf ha he (lt_of_le_of_ne z.2.2 hz')
      have g : (inDeg (flipTies f) p:ℝ) = 1 := flip_forces_full hn
      linarith only [e,g,outDeg_lower (flip_alt ha) hy v,show (y:ℝ) < 1 from hy]
    change volume.real {z | flipTies f (p.1,p.2,z) = true} = 0
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    rw [ae_iff] at eq
    simpa using eq

theorem flip_inverseD (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : I, inverseD (flipTies f) x ≤ inverseD f x ∧
      (∀ y : I, y < 1 → 1 < inverseD f x + inverseN f y →
        inverseD f x = inverseD (flipTies f) x) := by
  have w : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae (flip_zero_pair hf ha h)
  rw [Measure.volume_eq_prod] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a] with x hx
  have e : inverseD (flipTies f) x ≤ inverseD f x :=
    len_ae (hx.mono fun _ he => he.1)
  exact ⟨e,fun y hy hu => le_antisymm (len_ae (hx.mono fun _ he => he.2 y hy hu)) e⟩

#print axioms flip_inverseD
end Colouring.Continuum
