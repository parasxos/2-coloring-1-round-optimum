module

public import StrictOneFlatInitial
public import TreeLargeBlocks
public import TreeLargeChange

@[expose] public section


/-! A13. Exterior sections for the restricted comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l r : I} {p : Blocks}


def changesWithin (g h k : Rule) (r : I) := ∀ᵐ v : T, k v ≠ h v →
  v.1 ∈ Ioo (lowerCut g) r ∧ v.2.1 ∈ region g r ∧ v.2.2 ∈ region g r ∧
  (v.2.1 < lowerCut g → v.2.2 < lowerCut g)

variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (hr : (r:ℝ)=1-(l:ℝ)+bCut f)
  (hr' : ∀ᵐ i, σ l < i → i < r → p.lo i = σ l ∧ p.hi i = r)

include a hr in
lemma interior_lt : σ l < r := by
  change 1-(l:ℝ)<(r:ℝ)
  linarith only [hr,show 0 < bCut f from a.active.bpos]

include a b c hr hr'

lemma incoming_side : ∀ᵐ v : T, v.2.1 ∈ Ioo (lowerCut g) r → v.2.2 ∈ region g r →
    (v.1 < lowerCut (flipOuter g) → h v ≠ true) ∧ (r < v.1 → h v = true) := by
  have hs := interior_lt a hr
  have hq := Split.gap a (unitInterval.symm_le_symm.mpr c.flat)
  have ht := Layer.order a
  filter_upwards [c.idle,c.cube,c.wing,OneFlat.left_pin a b,
    measurePreserving_fst.quasiMeasurePreserving.ae (c.blocks.above_edge hs hr'),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae hr'),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v hi hc hw hp ha h' hn hx hy
  constructor
  · intro hu
    rw [hi (.inl (fun h => (hu.trans ht).not_gt h.1)),ne_eq,hp hu]
    have hu' : upperCut g < (v.2.1:ℝ) := by rw [a.upper,a.pin,←a.q_eq]; exact hx.1
    rw [upper_after_cut a.flat.alt hu']
    exact not_lt.mpr v.2.2.2.2
  · intro hu
    have hh := hs.trans hu
    rcases lt_or_gt_of_ne hn with h₀|h₀
    · exact (hw (hq.trans hh) hx.1 hy.1 h₀ (.inl hh)).mpr
        ⟨hh,hx.2.trans_le (ha hu).1⟩
    by_contra he
    obtain ⟨hs',hh',_⟩ := (hc (hq.trans hh) hx.1 h₀ (.inl hh)).mp he
    exact hu.not_ge (hh'.le.trans_eq (h' hs' hx.2).2)

lemma outgoing_side (hc : changesWithin g h k r) :
    ∀ᵐ v : T, v.1 ∈ region g r → v.2.1 ∈ region g r →
    (v.1 < lowerCut g → v.2.1 < lowerCut g) →
    (v.2.2 < lowerCut (flipOuter g) → k v ≠ true) ∧ (r < v.2.2 → k v = true) := by
  have hs := interior_lt a hr
  have he : edge g ≤ σ l := unitInterval.symm_le_symm.mpr (c.flat.trans_eq (OneFlat.end_cut a b))
  filter_upwards [hc,c.idle,c.cube,OneFlat.low_vanish a b,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (OneFlat.upper_fill a b)),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae hr'),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v hd hi hc' hv hf h' hn hn' hy hz hq
  constructor
  · intro hu
    have heq : k v = h v := by
      by_contra hn
      exact hu.not_gt (hd hn).2.2.1.1
    rw [heq,hi (.inr hu)]
    exact hv hz.1 hu
  · intro hu
    have heq : k v = h v := by
      by_contra hn
      exact hu.not_gt (hd hn).2.2.1.2
    rw [heq]
    rcases lt_or_gt_of_ne hn' with h₀|h₀
    · rw [hi (.inl (fun h => h₀.not_gt h.2.1))]
      exact hf ((he.trans_lt hs).trans hu) _ h₀ _ (lt_of_le_of_lt (lowerCut _).2.1 hy.1)
    have h₁ := lt_of_le_of_ne (le_of_not_gt (fun h => h₀.not_gt (hq h))) hn.symm
    by_contra hd'
    obtain ⟨hs',_,hh'⟩ := (hc' h₁ h₀ (h₀.trans (hz.2.trans hu)) (.inr (.inr (hs.trans hu)))).mp hd'
    exact (hs.trans hu).not_ge (hh'.le.trans_eq (h' hs' hz.2).1)

#print axioms incoming_side
#print axioms outgoing_side
end Colouring.Continuum.Large
