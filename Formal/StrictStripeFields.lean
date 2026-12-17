module

public import StrictStripeMark
public import TreeEndpoint

@[expose] public section

/-! Express both the marked and the original score through the same
two-dimensional integrals. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Colouring.Tree
open Collapse (Bounded bbits)
open Hessian

variable {f : Rule} {L C R : Table}

def left (f : Rule) (y : I) : Table := fun p => W f y p.1 p.2
def center (f : Rule) (y : I) : Table := fun p => W f p.1 y p.2
def right (f : Rule) (y : I) : Table := fun p => W f p.1 p.2 y

lemma bitW (f : Rule) (p : T) : bits f p = 0 ∨ bits f p = 1 := by
  by_cases h : p ∈ event f <;> simp [bits,h]

lemma left_bit (hf : Measurable f) (y : I) : Bit (left f y) :=
  ⟨(bbits hf).comp (by fun_prop),fun _ => bitW _ _⟩
lemma center_bit (hf : Measurable f) (y : I) : Bit (center f y) :=
  ⟨(bbits hf).comp (by fun_prop),fun _ => bitW _ _⟩
lemma right_bit (hf : Measurable f) (y : I) : Bit (right f y) :=
  ⟨(bbits hf).comp (by fun_prop),fun _ => bitW _ _⟩

lemma score_orig (hf : Measurable f) (y : I) :
    score f (left f y) (center f y) (right f y) = clone 1 (event f) y := by
  let l := (left_bit hf y).bd
  let c := (center_bit hf y).bd
  let r := (right_bit hf y).bd
  let tr := fun p : (Fin 3 → I) => (p 0,p 1,p 2)
  have st {F : T → ℝ} (h : Bounded F) : (∫ p, F p) = ∫ p, F (tr p) := by
    conv => lhs;rw [← triple_pres.map_eq,integral_map triple_pres.aemeasurable
      h.meas.aestronglyMeasurable]
  have sp {F : Table} (h : Bounded F) :
      (∫ p, F p) = ∫ p : Fin 3 → I, F (p 1,p 2) := by
    have e : (∫ p : T, F p.2) = ∫ p, F p := by
      rw [Measure.volume_eq_prod,integral_fun_snd,probReal_univ,one_smul]
    exact e.symm.trans (st (h.comp measurable_snd))
  have sx {F : Table} {G : T → ℝ} (a : Bounded F) (b : Bounded G) :
      hit F G = ∫ p : Fin 3 → I, F (p 0,p 1) * G (tr p) :=
    st ((a.comp (measurable_fst.prodMk measurable_snd.fst)).mul b)
  have eq (a b : T) : bits f a * bits f b = if f a && f b then (1:ℝ) else 0 := by
    cases ea : f a <;> cases eb : f b <;> simp [bits,event,indicator,ea,eb]
  have eq' (a : T) : bits f a = if f a then (1:ℝ) else 0 := by
    cases ea : f a <;> simp [bits,event,indicator,ea]
  rw [← score_eq,score,sp l,sp c,sp r,sx l (bbits hf),sx c (l.comp measurable_snd),
    sx r (c.comp measurable_snd),st ((bbits hf).mul (r.comp measurable_snd))]
  simp only [left,center,right,W,tr,eq,actionScore,one_mul]
  simp only [eq']
  rfl

def row (L : Table) (i : I) := ∫ z, L (i,z)
def col (L : Table) (i : I) := ∫ z, L (z,i)

lemma row_bd (hl : Bit L) : Bounded (row L) := hl.bd.row
lemma col_bd (hl : Bit L) : Bounded (col L) := (hl.bd.comp measurable_swap).row

lemma hit_row {B : T → ℝ} (hl : Bit L) (hb : Bounded B) :
    hit L B = ∫ p : Pair, L p * ∫ z, B (p.1,p.2,z) := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have hm := (hl.bd.comp (measurable_fst.prodMk measurable_snd.fst)).mul hb
  unfold hit
  rw [← mp.map_eq,integral_map mp.aemeasurable hm.meas.aestronglyMeasurable,
    Measure.volume_eq_prod,integral_prod _ (hm.comp mp.measurable).int]
  simp only [integral_const_mul]

lemma hit_col (hc : Bit C) (hl : Bit L) :
    hit C (fun p => L p.2) = ∫ p : Pair, col C p.1 * L p := by
  unfold hit
  rw [Measure.volume_eq_prod,integral_prod_symm _
    (((hc.bd.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hl.bd.comp measurable_snd)).int)]
  simp only [integral_mul_const,col]

lemma hit_both (hr : Bit R) (hc : Bit C) :
    hit R (fun p => C p.2) = ∫ b, col R b * row C b := by
  rw [hit_col hr hc,Measure.volume_eq_prod,integral_prod _
    (((col_bd hr).comp measurable_fst).mul hc.bd).int]
  simp only [integral_const_mul,row]

lemma right_charge (hf : Measurable f) (hr : Bit R) :
    (∫ p : T, bits f p * R p.2) = ∫ p : Pair, N f p.1 p.2 * R p := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ ((bbits hf).mul
    (hr.bd.comp measurable_snd)).int]
  simp only [integral_mul_const,Collapse.int_in hf]
  rfl

end Colouring.Continuum.Stripe
