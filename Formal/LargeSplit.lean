module

public import LargeProduct

@[expose] public section


/-! A12. The unordered three and four coordinate integrals expand
to the three decisions and the four collision charges, exactly. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {A B C : Slice} {a : I}

def fst₃ (g : Rule) (w : I) : Slice := fun p => U g (w,p.1,p.2)
def mid₃ (g : Rule) (w : I) : Slice := fun p => U g (p.1,w,p.2)
def end₃ (g : Rule) (w : I) : Slice := fun p => U g (p.1,p.2,w)

lemma fst_bd (hg : Measurable g) (w : I) : Bounded (fst₃ g w) :=
  (U_bd hg).comp (measurable_const.prodMk measurable_id)
lemma mid_bd' (hg : Measurable g) (w : I) : Bounded (mid₃ g w) :=
  (U_bd hg).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
lemma end_bd (hg : Measurable g) (w : I) : Bounded (end₃ g w) :=
  (U_bd hg).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

lemma split_M (hg : Measurable g) (a w : I) :
    face₃ a (U g) w = plane a w (fst₃ g w) +
      (plane a w (mid₃ g w) + plane a w (end₃ g w)) :=
  congrArg (_ + ·) (integral_add (row_bd (mid_bd' hg w) a w).int.integrableOn
    (row_bd (end_bd hg w) a w).int.integrableOn)

lemma inward {F G H : T → ℝ} (hf : Bounded F) (hg : Bounded G) (hh : Bounded H) (a w : I) :
    (∫ x in Ioo a w, (∫ y in Ioo a w, ∫ z in Ioo a w, F (x,y,z)) +
      ∫ y in Ioo a w, (∫ z in Ioo a w, G (x,y,z)) + ∫ z in Ioo a w, H (x,y,z)) =
    solid a w F+(solid a w G+solid a w H) := by
  let V := fun F : T → ℝ => fun p : Pair => ∫ z in Ioo a w, F (p.1,p.2,z)
  have bd {F : T → ℝ} (h : Bounded F) : Bounded (V F) :=
    slot_bd (h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) _ _
  have eq (x : I) :
      (∫ y in Ioo a w, (∫ z in Ioo a w, G (x,y,z)) + ∫ z in Ioo a w, H (x,y,z)) =
        row a w (V G) x + row a w (V H) x :=
    integral_add ((bd hg).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      ((bd hh).comp (measurable_const.prodMk measurable_id)).int.integrableOn
  simp_rw [eq]
  have iF := (row_bd (bd hf) a w).int.integrableOn (s:=Ioo a w)
  have iG := (row_bd (bd hg) a w).int.integrableOn (s:=Ioo a w)
  have iH := (row_bd (bd hh) a w).int.integrableOn (s:=Ioo a w)
  exact (integral_add iF (iG.add iH)).trans (congrArg (_+·) (integral_add iG iH))

def contact (a w : I) (A B : Slice) := ∫ y in Ioo a w, col a w A y * row a w B y

lemma split_J (hg : Measurable g) (w : I) :
    face₄ (small g) (UU g) w = plane (small g) w (fst₃ g w * forward g w) +
      (contact (small g) w (mid₃ g w) (fst₃ g w) +
      (contact (small g) w (end₃ g w) (mid₃ g w) +
        plane (small g) w (end₃ g w * backward g w))) := by
  have ha := fst_bd hg w
  have hb := end_bd hg w
  have hc := mid_bd' hg w
  have hh : ∀ {A B : Slice}, Bounded A → Bounded B →
      Bounded (fun p : T => A (p.1,p.2.1)*B p.2) :=
    fun hu hv => (hu.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hv.comp measurable_snd)
  have he := inward (hh hc ha) (hh hb hc) ((U_bd hg).mul (hb.comp measurable_snd)) (small g) w
  rw [contact,contact,← link hc ha,← link hb hc,← last_link hg hb,← first_link]
  exact congrArg (_+·) he

#print axioms split_J
end Colouring.Continuum.Large
