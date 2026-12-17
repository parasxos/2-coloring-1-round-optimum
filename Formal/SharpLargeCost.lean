module

public import SharpLargePins

@[expose] public section


/-! A12. Measurability and the exterior collision charge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip OneFlat
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

abbrev small (g : Rule) := lowerCut (flipOuter g)
abbrev domain (g : Rule) (l : I) := Ioo (small g) (σ l)
abbrev Fwd (g : Rule) (l : I) := incomingTrace g l * forward g (σ l)
abbrev Bwd (g : Rule) (l : I) := outgoingTrace g l * backward g (σ l)

lemma U_bd (hg : Measurable g) : Bounded (U g) := Bounded.one.sub (Collapse.bbits hg)
lemma U_nn (g : Rule) (v : T) : 0 ≤ U g v := sub_nonneg.mpr (bits_bounds g v).2

lemma slot_bd {F : Pair × I → ℝ} (h : Bounded F) (i j : I) :
    Bounded (fun v => ∫ z in Ioo i j, F (v,z)) := by
  let S := {v : Pair × I | v.2 ∈ Ioo i j}
  have hh := (h.indicator (show MeasurableSet S from measurableSet_Ioo.preimage measurable_snd)).row
  have he : (fun v => ∫ z in Ioo i j, F (v,z)) = fun v => ∫ z, S.indicator F (v,z) := by
    funext v
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z∈Ioo i j
    · rw [indicator_of_mem hz,indicator_of_mem (show (v,z)∈S from hz)]
    rw [indicator_of_notMem hz,indicator_of_notMem (show (v,z)∉S from hz)]
  rw [he]
  exact hh

lemma forward_bd (hg : Measurable g) (w : I) : Bounded (forward g w) :=
  slot_bd ((U_bd hg).comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))) _ _

lemma backward_bd (hg : Measurable g) (w : I) : Bounded (backward g w) :=
  slot_bd ((U_bd hg).comp measurable_swap) _ _

lemma Fwd_bd (hg : Measurable g) (l : I) : Bounded (Fwd g l) :=
  (incoming_bd hg l).mul (forward_bd hg _)
lemma Bwd_bd (hg : Measurable g) (l : I) : Bounded (Bwd g l) :=
  (outgoing_bd hg l).mul (backward_bd hg _)

lemma Fwd_nn (g : Rule) (l : I) (v : Pair) : 0 ≤ Fwd g l v :=
  mul_nonneg (ind_box _ _).1 (integral_nonneg (fun _ => U_nn _ _))
lemma Bwd_nn (g : Rule) (l : I) (v : Pair) : 0 ≤ Bwd g l v :=
  mul_nonneg (ind_box _ _).1 (integral_nonneg (fun _ => U_nn _ _))

include a hl
lemma prior_price (hy : y ∈ J g l) :
    ∀ᵐ x:I, q g-t g-exc g x ≤ backward g (σ l) (x,y) := by
  filter_upwards [P₁_bound a] with x hx
  have hc := (left_core a.term.sel).trans hl
  have hi := ((U_bd a.flat.meas).comp (measurable_id.prodMk
    (measurable_const (a:=(x,y))))).int
  have he : (∫ z in Strip.band g, U g (z,x,y)) ≤ backward g (σ l) (x,y) :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => U_nn g _)
      (Eventually.of_forall fun _ h => ⟨h.1,h.2.trans hc⟩)
  have he' : (∫ z in Strip.band g, U g (z,x,y)) = q g-t g-P₁ g x y := by
    unfold U P₁ Hessian.W
    have hi : Integrable (fun z => bits g (z,x,y)) volume :=
      ((Collapse.bbits a.flat.meas).comp (measurable_id.prodMk measurable_const)).int
    rw [integral_sub (integrable_const _) hi.integrableOn,
      setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel]
  exact (sub_le_sub_left (hx y (hy.2.trans_le (σ l).2.2)) _).trans (he'.symm.trans_le he)

include b
lemma charge (hy : y ∈ J g l) :
    (q g-t g)*kLength g l y - min (area f) ((q g-t g)*kLength g l y) ≤
      col (small g) (σ l) (Bwd g l) y := by
  let d := q g-t g
  let V := fun x => outgoingTrace g l (x,y)
  let H := fun x => Bwd g l (x,y)
  have hi : Bounded V := (outgoing_bd a.flat.meas l).comp
    (measurable_id.prodMk measurable_const)
  have hh : Bounded H := (Bwd_bd a.flat.meas l).comp
    (measurable_id.prodMk measurable_const)
  have he : (∫ x in J g l, d*V x-exc g x) ≤ ∫ x in J g l, H x := by
    apply setIntegral_mono_on_ae (((hi.int.const_mul d).sub (exc_int g)).integrableOn)
      hh.int.integrableOn measurableSet_Ioo
    filter_upwards [prior_price a hl hy] with x hx _
    have hb : V x ∈ Icc (0:ℝ) 1 := ind_box _ _
    change d*V x-exc g x ≤ V x * backward g (σ l) (x,y)
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hx hb.1,
      mul_le_of_le_one_left (show 0 ≤ exc g x from measureReal_nonneg) hb.2]
  rw [integral_sub (hi.int.const_mul d).integrableOn (exc_int g).integrableOn,
    integral_const_mul,price_mass a b hl.le] at he
  have hn : ∀ x, 0 ≤ H x := fun _ => Bwd_nn _ _ _
  have hs : (∫ x in J g l, H x) ≤ ∫ x in domain g l, H x :=
    setIntegral_mono_set hh.int.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall fun _ h => ⟨a.term.sel.orient.trans_lt h.1,h.2⟩)
  rcases le_total (area f) ((q g-t g)*kLength g l y) with h|h
  · rw [min_eq_left h]
    exact he.trans hs
  rw [min_eq_right h,sub_self]
  exact integral_nonneg hn

#print axioms charge
end Colouring.Continuum.Large
