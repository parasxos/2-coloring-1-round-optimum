module

public import TreeStripBase
public import TreeCollapseSlots

@[expose] public section


/-! A09. Weighted exact variation between two arbitrary parent rules.
The previous price is evaluated at the old rule and the following
price at the new rule, so no collision term is discarded. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

def value (h : Rule) (w : I → ℝ) :=
  ∫ p : Tree.Quad, power₄ w p*(bits h p.2-Collapse.coll h p)

def mass₃ (w : I → ℝ) (p : T) := w p.1*(w p.2.1*w p.2.2)
def inc (h : Rule) (w : I → ℝ) (x : Pair) := ∫ z, w z*bits h (z,x)
def out (h : Rule) (w : I → ℝ) (x : Pair) := ∫ z, w z*bits h (x.1,x.2,z)

lemma b₃ (hw : Bounded w) : Bounded (mass₃ w) :=
  (hw.comp measurable_fst).mul ((hw.comp measurable_snd.fst).mul (hw.comp measurable_snd.snd))

lemma b₄ (hw : Bounded w) : Bounded (power₄ w) :=
  (hw.comp measurable_fst).mul ((b₃ hw).comp measurable_snd)

lemma binc (hh : Measurable h) (hw : Bounded w) : Bounded (inc h w) :=
  ((hw.comp measurable_snd).mul ((bbits hh).comp measurable_swap)).row

lemma bout (hh : Measurable h) (hw : Bounded w) : Bounded (out h w) :=
  ((hw.comp measurable_snd).mul ((bbits hh).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).row

lemma bval (hh : Measurable h) (hw : Bounded w) :
    Bounded (fun p : Tree.Quad => power₄ w p*(bits h p.2-Collapse.coll h p)) :=
  (b₄ hw).mul (((bbits hh).comp measurable_snd).sub (Collapse.bcoll hh))

lemma int_val (hh : Measurable h) (hk : Measurable k) (hw : Bounded w) :
    value k w-value h w = ∫ x : T, mass₃ w x*(bits k x-bits h x)*
      ((∫ z, w z)-inc h w (x.1,x.2.1)-out k w x.2) := by
  let L := fun p : Tree.Quad => power₄ w p*(bits k p.2-bits h p.2)*(1-bits h (left p))
  let R := fun p : Tree.Quad => power₄ w p*(bits k p.2-bits h p.2)*
    bits k (p.2.2.1,p.2.2.2,p.1)
  have bd := (b₄ hw).mul (((bbits hk).sub (bbits hh)).comp (measurable_snd (α:=I)))
  have il : Bounded L := bd.mul ((Bounded.const 1).sub ((bbits hh).comp left_meas))
  have ir : Bounded R := bd.mul ((bbits hk).comp
    (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.prodMk measurable_fst)))
  have he : value k w - value h w = (∫ p, L p) - ∫ p, R p := by
    have hm := integral_map (μ:=volume) rot_pres.aemeasurable ir.meas.aestronglyMeasurable
    rw [rot_pres.map_eq] at hm
    rw [hm]
    -- Rotate the following price, leaving the preceding term in place.
    erw [value,value,← integral_sub (bval hk hw).int (bval hh hw).int,
      ← integral_sub il.int (rot_pres.integrable_comp_of_integrable ir.int)]
    apply integral_congr_ae
    filter_upwards with p
    simp only [L,R,power₄,Collapse.coll,Function.comp_apply,rot,left]
    ring
  rw [he,← integral_sub il.int ir.int,Measure.volume_eq_prod,
    integral_prod_symm _ (il.sub ir).int]
  apply integral_congr_ae
  filter_upwards with x
  have bi : Bounded (fun z => w z*bits h (z,x.1,x.2.1)) :=
    hw.mul ((bbits hh).comp (measurable_id.prodMk measurable_const))
  have bo : Bounded (fun z => w z*bits k (x.2.1,x.2.2,z)) :=
    hw.mul ((bbits hk).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  unfold inc out
  rw [← integral_sub hw.int bi.int,← integral_sub (hw.sub bi).int bo.int,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [L,R,power₄,mass₃,left]
  ring

lemma plain (hh : Measurable h) : value h 1 = M (event h)-J (event h) := by
  have e := payoff_zero (event_meas hh) 1
  simp_rw [Collapse.centered hh,one_mul] at e
  rw [integral_sub ((((bbits hh).comp (measurable_snd (α:=I))).sub
    (Collapse.bcoll hh)).int) (integrable_const _),integral_const,probReal_univ,one_smul] at e
  simpa only [value,power₄,Pi.one_apply,one_mul] using sub_eq_zero.mp e

lemma best (hh : Measurable h) (ho : Optimal 0 h) : Best 1 (event h) := by
  intro u hu
  have e := ho (decoder u) (decoder_meas hu)
  simp only [point,tilt,decoder_score hu,agreement_event hh] at e
  change 1*M u-J u ≤ 1*mean h-J (event h)
  linarith only [e]

lemma val_max (hh : Measurable h) (ho : Optimal 0 h) (hk : Measurable k) :
    value k 1 ≤ value h 1 := by
  rw [plain hh,plain hk]
  simpa only [one_mul] using best hh ho (event k) (event_meas hk)

#print axioms int_val
end Colouring.Continuum.Strip.Split
