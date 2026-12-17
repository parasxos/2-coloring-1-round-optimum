module

public import StrictFlatPair

@[expose] public section


/-! A15. Classify all triples in the symmetrically restricted parent rule. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


def L (g : Rule) (l : I) := Ioo l (lowerCut (flipOuter g))
def P (g : Rule) (l : I) := tailSet g (σ l)
def Z (g : Rule) (l : I) := Ioo (lowerCut g) (σ l)
def S (g : Rule) (l : I) := L g l ∪ P g l
def A₀ (g : Rule) (l : I) := L g l ×ˢ ((L g l ×ˢ Z g l) ∪ pairSet g (σ l))
def B₀ (g : Rule) (l : I) := P g l ×ˢ L g l ×ˢ S g l
def R₀ (g : Rule) (l : I) := event g ∩ hcube (P g l)
def hits (g : Rule) (l : I) := A₀ g l ∪ B₀ g l ∪ R₀ g l

lemma low_ne_high (g : Rule) (l : I) : Disjoint (L g l) (P g l) :=
  disjoint_left.mpr fun _ h h' => h.2.not_gt h'.1

lemma low_high {x : I} (hx : x∈L g l) (hy : x∈P g l) : False := hx.2.not_gt hy.1

variable (hl : (l:ℝ)<t g)
include a hl
lemma strip_high (hx : x∈Z g l) : x∈P g l := ⟨a.term.sel.orient.trans_lt hx.1,hx.2⟩
lemma band_high (hx : x∈Strip.band g) : x∈P g l :=
  ⟨hx.1,hx.2.trans ((left_core a.term.sel).trans (unitInterval.symm_lt_symm.mpr hl))⟩
lemma low_below (hx : x∈L g l) : x<lowerCut g := hx.2.trans_le a.term.sel.orient

include b
theorem triple_count : event g ∩ hcube (S g l) =ᵐ[volume] hits g l := by
  let c := flat a b
  have hc : lowerCut g < σ l := (left_core a.term.sel).trans (unitInterval.symm_lt_symm.mpr hl)
  have he : ∀ᵐ z:I, lowerCut g < z → upperTrace g z=1 := by
    filter_upwards with z hz
    exact upper_after_cut a.flat.alt (by rw [a.upper,a.pin,← a.q_eq];exact hz)
  have my : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [left_pin a b,low_fill a b,low_vanish a b,
    my.quasiMeasurePreserving.ae c.flat,my.quasiMeasurePreserving.ae he,
    my.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with v hp hf hz hv hu hn
  constructor
  · rintro ⟨hb,hx,hy,hw⟩
    change g v=true at hb
    rcases hx with hx|hx
    · refine .inl (.inl ⟨hx,?_⟩)
      have ht := (hp hx.2).mp hb
      rcases hy with hy|hy
      · rw [hv hy.2] at ht
        exact .inl ⟨hy,ht,hw.elim (fun h => (ht.not_gt (low_below a hl h)).elim) And.right⟩
      rcases lt_or_gt_of_ne hn with hh|hh
      · have hk : gate g v.2.1 v.2.2 := ⟨⟨hy.1,hh⟩,ht⟩
        exact .inr ⟨hk,hw.elim (fun h => (hk.high.not_gt (low_below a hl h)).elim) And.right⟩
      rw [hu hh] at ht
      exact (ht.not_ge v.2.2.2.2).elim
    rcases hy with hy|hy
    · exact .inl (.inr ⟨hx,hy,hw⟩)
    exact .inr ⟨hb,hx,hy,hw.resolve_left fun h => hz hy.1 h.2 hb⟩
  rintro ((⟨hx,h⟩|⟨hx,hy,hw⟩)|⟨hb,hx,hy,hw⟩)
  · rcases h with ⟨hy,hw⟩|⟨hg,hw⟩
    · exact ⟨(hp hx.2).mpr ((hv hy.2).trans_lt hw.1),.inl hx,.inl hy,.inr (strip_high a hl hw)⟩
    exact ⟨(hp hx.2).mpr hg.2,.inl hx,.inr (band_high a hl hg.1),.inr (strip_high a hl ⟨hg.high,hw⟩)⟩
  · exact ⟨hf hx.1 hy.2,.inr hx,.inl hy,hw⟩
  exact ⟨hb,.inr hx,.inr hy,.inr hw⟩

#print axioms triple_count

end Colouring.Continuum.OneFlat
