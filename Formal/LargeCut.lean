module

public import LargeIntegral
public import StrictLargeSlab

@[expose] public section


/-! A12. Extend the last slab down to d, freezing all smaller windows.
This is a trial in the original algorithm space. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

def cell (g : Rule) (w : I) := tailSet g w ×ˢ tailSet g w ×ˢ tailSet g w
def ringSet (g : Rule) (d r : I) := cell g r \ cell g d
def selected (g : Rule) (d r : I) := midSet g d r ∪ endSet g d r

open Classical in
def trial (g h : Rule) (d r : I) : Rule := fun v =>
  if v ∈ ringSet g d r then (if v ∈ selected g d r then false else true) else h v

lemma cell_meas (g : Rule) (w : I) : MeasurableSet (cell g w) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

lemma sel_meas (ha : Alternating g) (d r : I) : MeasurableSet (selected g d r) :=
  (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).union
    (((pair_meas ha r).preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      (measurableSet_Ioo.preimage measurable_snd.snd))

open Classical in
lemma trial_meas (ha : Alternating g) (hh : Measurable h) (d r : I) :
    Measurable (trial g h d r) :=
  Measurable.ite ((cell_meas g r).diff (cell_meas g d))
    (Measurable.ite (sel_meas ha d r) measurable_const measurable_const) hh

lemma trial_eq {v : T} (hx : v ∈ ringSet g d r) : trial g h d r v ≠ true ↔ v ∈ selected g d r := by
  simp [trial,hx]

include a
lemma sel_sub (hd : edge g ≤ d) (hr : d < r) : selected g d r ⊆ ringSet g d r := by
  have ht := a.term.sel.orient.trans_lt ((left_core a.term.sel).trans_le hd)
  rintro v (h|h)
  · exact ⟨⟨h.1,⟨ht.trans h.2.1.1,h.2.1.2⟩,h.2.2.1,h.2.2.2.trans hr⟩,fun e =>
      h.2.1.1.not_gt e.2.1.2⟩
  exact ⟨⟨⟨h.1.1.1.1,h.1.1.1.2.trans (((left_core a.term.sel).trans_le hd).trans hr)⟩,
    ⟨a.term.sel.orient.trans_lt h.1.1.high,h.1.2⟩,ht.trans h.2.1,h.2.2⟩,
    fun e => h.2.1.not_gt e.2.2.2⟩

lemma trial_single (hd : edge g ≤ d) (hr : d < r) (h : Rule) :
    piece g (trial g h d r) r \ piece g (trial g h d r) d =ᵐ[volume] selected g d r := by
  refine Eventually.of_forall fun v => ⟨fun h => ?_,fun hm => ?_⟩
  · have he : v∈ringSet g d r := ⟨h.1.2,fun e => h.2 ⟨h.1.1,e⟩⟩
    exact (trial_eq he).mp h.1.1
  have he := sel_sub a hd hr hm
  exact ⟨⟨(trial_eq he).mpr hm,he.1⟩,fun e => he.2 e.2⟩

include b c
lemma trial_entry (hd : edge g ≤ d) (r : I) :
    ∀ᵐ v : T, lowerCut (flipOuter g) < v.1 → gate g v.2.1 v.2.2 →
      trial g h d r v = true := by
  filter_upwards [entry a b c] with v hv hx hy
  by_cases he : v ∈ ringSet g d r
  · by_contra hb
    rcases (trial_eq he).mp hb with hm|hm
    · exact hy.1.2.not_gt (((left_core a.term.sel).trans_le hd).trans hm.2.1.1)
    exact hy.1.2.not_gt hm.1.1.high
  simpa only [trial,ite_eq_right he] using hv hx hy

#print axioms trial_single
end Colouring.Continuum.Large
