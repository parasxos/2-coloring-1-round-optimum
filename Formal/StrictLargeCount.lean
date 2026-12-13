import StrictLargeActions

/-! A12. Charge products at their first encounter with the new strip. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


def tailSet (g : Rule) (r : I) := Ioo (lowerCut (flipOuter g)) r
def pairSet (g : Rule) (r : I) := {u : Pair | gate g u.1 u.2 ∧ u.2 < r}
def midSet (g : Rule) (d r : I) := tailSet g r ×ˢ Ioo d r ×ˢ tailSet g d
def endSet (g : Rule) (d r : I) := {v:T | (v.1,v.2.1) ∈ pairSet g r ∧ v.2.2 ∈ Ioo d r}
def productSet (g : Rule) (d r : I) :=
  {v:Tree.Quad | Tree.left v ∈ endSet g d r ∧ v.2.2.2 ∈ tailSet g d}

variable {d : I} (c : Prefix f g h l p) (k : Slab p l d r)
include a b c k

theorem single_diff : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r := by
  have hq := (left_core a.term.sel).trans_le (slab_edge a b c k)
  have ht := a.term.sel.orient.trans_lt hq
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [bad_first a b c k,high_first a b c k,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne d),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    my.quasiMeasurePreserving.ae (volume.ae_ne d),mz.quasiMeasurePreserving.ae (volume.ae_ne d)]
    with v hb hh hx hn hy hz
  have hv : v.1 ∈ tailSet g r → v.2.1 ∈ tailSet g r → v.2.2 ∈ tailSet g r →
      (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2) →
      (h v ≠ true ↔ d<v.2.1 ∧ v.2.2<d ∨ gate g v.1 v.2.1 ∧ d<v.2.2) := by
    intro h₁ h₂ h₃ he
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [hb h₁.1 hl (he.resolve_left (hl.trans hq).not_gt)]
      refine ⟨?_,fun h => h.imp_left And.left⟩
      rintro (h|h)
      · rcases lt_or_gt_of_ne hz with h'|h'
        · exact .inl ⟨h,h'⟩
        exact .inr ⟨⟨⟨h₁.1,hl⟩,lt_of_le_of_lt (show upperTrace g v.1 ≤ edge g from
          a.flat.cap _ hl) ((slab_edge a b c k).trans_lt h)⟩,h'⟩
      exact .inr h
    rw [hh hl h₁.2 h₂.1 h₂.2 h₃.1 he]
    exact ⟨Or.inl,fun h => h.resolve_right fun he => hl.not_gt he.1.1.2⟩
  apply propext
  constructor
  · intro hm
    obtain ⟨hh,h₁,h₂,h₃⟩ := hm.1
    have hu : d<v.1 ∨ d<v.2.1 ∨ d<v.2.2 := by
      by_contra! h
      exact hm.2 ⟨hh,⟨h₁.1,lt_of_le_of_ne h.1 hx⟩,⟨h₂.1,lt_of_le_of_ne h.2.1 hy⟩,
        h₃.1,lt_of_le_of_ne h.2.2 hz⟩
    rcases (hv h₁ h₂ h₃ hu).mp hh with h|h
    · exact .inl ⟨h₁,⟨h.1,h₂.2⟩,h₃.1,h.2⟩
    exact .inr ⟨⟨h.1,h₂.2⟩,h.2,h₃.2⟩
  rintro (h|h)
  · have h₂ : v.2.1 ∈ tailSet g r := ⟨ht.trans h.2.1.1,h.2.1.2⟩
    have h₃ : v.2.2 ∈ tailSet g r := ⟨h.2.2.1,h.2.2.2.trans k.span⟩
    have he := (hv h.1 h₂ h₃ (.inr (.inl h.2.1.1))).mpr (.inl ⟨h.2.1.1,h.2.2.2⟩)
    exact ⟨⟨he,h.1,h₂,h₃⟩,fun h' => h.2.1.1.not_gt h'.2.2.1.2⟩
  have h₁ : v.1 ∈ tailSet g r := ⟨h.1.1.1.1,h.1.1.1.2.trans (hq.trans k.span)⟩
  have h₂ : v.2.1 ∈ tailSet g r := ⟨a.term.sel.orient.trans_lt h.1.1.high,h.1.2⟩
  have h₃ : v.2.2 ∈ tailSet g r := ⟨ht.trans h.2.1,h.2.2⟩
  have he := (hv h₁ h₂ h₃ (.inr (.inr h.2.1))).mpr (.inr ⟨h.1.1,h.2.1⟩)
  exact ⟨⟨he,h₁,h₂,h₃⟩,fun h' => h.2.1.not_gt h'.2.2.2.2⟩

omit a b c k in
theorem joint_diff_of (ho : lowerCut (flipOuter g)≤lowerCut g)
    (he : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true)
    (hs : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    both (piece g h r) \ both (piece g h d) =ᵐ[volume] productSet g d r := by
  have ml : MeasurePreserving Tree.left volume volume := measurePreserving_snd.comp rot_pres
  have mr : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
  filter_upwards [ml.quasiMeasurePreserving.ae hs,
    mr.quasiMeasurePreserving.ae hs,ml.quasiMeasurePreserving.ae he]
    with v hl hr he
  apply propext
  constructor
  · intro hv
    have h₁ : Tree.left v ∉ piece g h d := by
      intro hx
      have hy : v.2 ∉ piece g h d := fun h => hv.2 ⟨hx,h⟩
      rcases (iff_of_eq hr).mp ⟨hv.1.2,hy⟩ with h|h
      · exact h.2.1.1.not_gt hx.2.2.2.2
      exact hv.1.1.1 (he hx.2.1.1 h.1.1)
    have h₂ : v.2 ∉ piece g h d := by
      intro hx
      rcases (iff_of_eq hl).mp ⟨hv.1.1,h₁⟩ with h|h
      · exact h.2.1.1.not_gt hx.2.1.2
      exact h.2.1.not_gt hx.2.2.1.2
    rcases (iff_of_eq hr).mp ⟨hv.1.2,h₂⟩ with hr'|hr'
    · rcases (iff_of_eq hl).mp ⟨hv.1.1,h₁⟩ with hl'|hl'
      · exact (hr'.2.1.1.not_gt hl'.2.2.2).elim
      exact ⟨hl',hr'.2.2⟩
    exact (hv.1.1.1 (he hv.1.1.2.1.1 hr'.1.1)).elim
  intro hv
  have hi := (iff_of_eq hl).mpr (.inr hv.1)
  have hm : v.2 ∈ midSet g d r :=
    ⟨⟨ho.trans_lt hv.1.1.1.high,hv.1.1.2⟩,hv.1.2,hv.2⟩
  exact ⟨⟨hi.1,((iff_of_eq hr).mpr (.inl hm)).1⟩,fun h => hi.2 h.1⟩

theorem joint_diff :
    both (piece g h r) \ both (piece g h d) =ᵐ[volume] productSet g d r :=
  joint_diff_of a.term.sel.orient (entry a b c) (single_diff a b c k)

#print axioms joint_diff_of
#print axioms single_diff
#print axioms joint_diff

end Colouring.Continuum.Large
