module

public import StrictCrossActions

@[expose] public section


/-! R07. The reset installs exactly the geometry used in the crossing test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

variable {β : I} (ha : area f=0) (d : Wide g h l β) (hl : (l:ℝ)<t g)
open Strip.Layer
include a b c ha d hl

lemma ring_count : piece g (extendRule g h l β) (σ l) \ piece g (extendRule g h l β) (σ β)
    =ᵐ[volume] midSet g (σ β) (σ l) ∪ endSet g (σ β) (σ l) := by
  have hw : σ β<σ l := unitInterval.symm_lt_symm.mpr d.wider
  have hq := gap a d
  have ht := a.term.sel.orient.trans_lt hq
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [ring_action a b c ha d hl,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),
    my.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (σ β))]
    with v hv hx hy hz
  constructor
  · intro hm
    obtain ⟨hh,h₁,h₂,h₃⟩ := hm.1
    have hu : σ β<v.1 ∨ σ β<v.2.1 ∨ σ β<v.2.2 := by
      by_contra! h
      exact hm.2 ⟨hh,⟨h₁.1,lt_of_le_of_ne h.1 hx⟩,⟨h₂.1,lt_of_le_of_ne h.2.1 hy⟩,
        h₃.1,lt_of_le_of_ne h.2.2 hz⟩
    rcases (hv h₁ h₂ h₃ hu).mp hh with h|h
    · exact .inl ⟨h₁,⟨h.1,h₂.2⟩,h₃.1,h.2⟩
    exact .inr ⟨⟨h.1,h₂.2⟩,h.2,h₃.2⟩
  rintro (h|h)
  · have h₂ : v.2.1 ∈ tailSet g (σ l) := ⟨ht.trans h.2.1.1,h.2.1.2⟩
    have h₃ : v.2.2 ∈ tailSet g (σ l) := ⟨h.2.2.1,h.2.2.2.trans hw⟩
    have he := (hv h.1 h₂ h₃ (.inr (.inl h.2.1.1))).mpr (.inl ⟨h.2.1.1,h.2.2.2⟩)
    exact ⟨⟨he,h.1,h₂,h₃⟩,fun h' => h.2.1.1.not_gt h'.2.2.1.2⟩
  have h₁ : v.1 ∈ tailSet g (σ l) := ⟨h.1.1.1.1,h.1.1.1.2.trans (hq.trans hw)⟩
  have h₂ : v.2.1 ∈ tailSet g (σ l) := ⟨a.term.sel.orient.trans_lt h.1.1.high,h.1.2⟩
  have h₃ : v.2.2 ∈ tailSet g (σ l) := ⟨ht.trans h.2.1,h.2.2⟩
  have he := (hv h₁ h₂ h₃ (.inr (.inr h.2.1))).mpr (.inr ⟨h.1.1,h.2.1⟩)
  exact ⟨⟨he,h₁,h₂,h₃⟩,fun h' => h.2.1.not_gt h'.2.2.2.2⟩

#print axioms ring_count


end Colouring.Continuum.CrossStrip
