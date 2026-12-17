module

public import SharpPairs

@[expose] public section


/-!
C10. A low-rank involution and the measure-preserving substitution on a
four-word. Each conditional coordinate change preserves its own condition.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def reflectLow (s x : I) : I :=
  if x ∈ Ioo (0:I) s then
    ⟨max 0 ((s:ℝ)-x),le_max_left _ _,max_le zero_le_one
      ((sub_le_self _ x.2.1).trans s.2.2)⟩
  else x

variable {s x q t : I}

theorem reflectLow_meas (s : I) : Measurable (reflectLow s) := by
  unfold reflectLow
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_id

theorem reflectLow_val (hx : x ∈ Ioo (0:I) s) :
    (reflectLow s x:ℝ) = (s:ℝ)-x := by
  rw [reflectLow,ite_eq_left hx]
  exact max_eq_right (sub_nonneg.mpr hx.2.le)

theorem reflectLow_fix (hx : s ≤ x) : reflectLow s x = x :=
  ite_eq_right fun h => h.2.not_ge hx

theorem reflectLow_pos (s : I) (hx : 0 < x) : 0 < reflectLow s x := by
  rcases lt_or_ge x s with h|h
  · change (0:ℝ) < reflectLow s x
    rw [reflectLow_val ⟨hx,h⟩]
    exact sub_pos.mpr h
  · rwa [reflectLow_fix h]

theorem reflectLow_lt (ht : s ≤ t) (x : I) : reflectLow s x < t ↔ x < t := by
  rcases lt_or_ge x s with h|h
  · refine iff_of_true ?_ (h.trans_le ht)
    by_cases hx : 0 < x
    · change (reflectLow s x:ℝ) < t
      rw [reflectLow_val ⟨hx,h⟩]
      exact lt_of_lt_of_le (sub_lt_self _ hx) ht
    · simpa [reflectLow,hx] using h.trans_le ht
  · rw [reflectLow_fix h]

theorem lt_reflectLow (ht : s ≤ t) (x : I) : t < reflectLow s x ↔ t < x := by
  rcases lt_or_ge x s with h|h
  · exact iff_of_false ((reflectLow_lt ht x).mpr (h.trans_le ht)).not_gt (h.trans_le ht).not_gt
  · rw [reflectLow_fix h]

theorem reflectLow_involution (s : I) : Function.Involutive (reflectLow s) := by
  intro x
  by_cases hx : x ∈ Ioo (0:I) s
  · apply Subtype.ext
    rw [reflectLow_val ⟨reflectLow_pos s hx.1,(reflectLow_lt le_rfl _).mpr hx.2⟩,
      reflectLow_val hx,sub_sub_cancel]
  · simp [reflectLow,hx]

theorem reflectLow_pres (s : I) : MeasurePreserving (reflectLow s) volume volume := by
  refine ⟨reflectLow_meas s,Measure.ext_of_Iic _ _ ?_⟩
  intro y
  rw [Measure.map_apply (reflectLow_meas s) measurableSet_Iic]
  rcases le_or_gt s y with h|h
  · have he : reflectLow s ⁻¹' Iic y = Iic y := by
      ext x
      exact not_lt.symm.trans ((not_congr (lt_reflectLow h x)).trans not_lt)
    rw [he]
  · let z : I := ⟨(s:ℝ)-y,sub_nonneg.mpr h.le,(sub_le_self _ y.2.1).trans s.2.2⟩
    have he : (reflectLow s ⁻¹' Iic y) =ᵐ[volume] Icc z s := by
      filter_upwards [Measure.ae_ne volume (0:I),Measure.ae_ne volume s] with x hx hx'
      rcases lt_or_gt_of_ne hx' with hxs|hsx
      · have hp : (0:I) < x := lt_of_le_of_ne x.2.1 hx.symm
        change (reflectLow s x:ℝ) ≤ y ↔ (s:ℝ)-y ≤ x ∧ x ≤ s
        rw [reflectLow_val ⟨hp,hxs⟩,and_iff_left hxs.le,sub_le_comm]
      · simp [reflectLow_fix hsx.le,not_le.mpr hsx,not_le.mpr (h.trans hsx)]
    rw [measure_congr he,unitInterval.volume_Icc,unitInterval.volume_Iic]
    simp [z]

private theorem pres_if {X : Type} [MeasureSpace X] {u : X → X}
    (hu : MeasurePreserving u volume volume) {P : X → Prop} [DecidablePred P]
    (hp : MeasurableSet {p | P p}) (he : ∀ x, P (u x) ↔ P x) :
    MeasurePreserving (fun x => if P x then u x else x) volume volume := by
  let v := fun x => if P x then u x else x
  have hm : Measurable v := Measurable.ite hp hu.measurable measurable_id
  refine ⟨hm,?_⟩
  ext A hA
  let B := {x | P x}
  have eq : v ⁻¹' A = (u ⁻¹' (A ∩ B)) ∪ (A ∩ Bᶜ) := by
    ext x
    simp only [v,B,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,he]
    split <;> simp_all
  have hd : Disjoint (u ⁻¹' (A ∩ B)) (A ∩ Bᶜ) :=
    disjoint_left.mpr fun x hx hx' => hx'.2 ((he x).mp hx.2)
  rw [Measure.map_apply hm hA,eq,measure_union hd (hA.inter hp.compl),
    hu.measure_preimage (hA.inter hp).nullMeasurableSet]
  exact measure_inter_add_sdiff A hp

def chooseLow (s t x i : I) := if x < t then reflectLow s i else i

def markTriple (s t : I) (p : T) : T := (reflectLow s p.1,chooseLow s t p.1 p.2.1,p.2.2)

theorem markTriple_pres (s t : I) : MeasurePreserving (markTriple s t) volume volume := by
  have hp := pres_if (u := fun p : T => (p.1,reflectLow s p.2.1,p.2.2))
    ((MeasurePreserving.id volume).prod ((reflectLow_pres s).prod (MeasurePreserving.id volume)))
    (P := fun p : T => p.1 < t) (measurableSet_lt measurable_fst measurable_const) (fun _ => Iff.rfl)
  have he : markTriple s t = (Prod.map (reflectLow s) (id : I × I → I × I)) ∘
      (fun p : T => if p.1 < t then (p.1,reflectLow s p.2.1,p.2.2) else p) := by
    funext p
    by_cases h : p.1 < t <;> simp [markTriple,chooseLow,h,Prod.map_apply] <;> rfl
  rw [he]
  exact ((reflectLow_pres s).prod (MeasurePreserving.id volume)).comp hp

def markQuad (s t q : I) (p : Tree.Quad) : Tree.Quad :=
  (reflectLow s p.1,
    if p.1 < t ∨ q < p.2.2.1 then reflectLow s p.2.1 else p.2.1,
    chooseLow s t p.2.1 p.2.2.1,p.2.2.2)

theorem markQuad_pres (s t q : I) (hq : s ≤ q) :
    MeasurePreserving (markQuad s t q) volume volume := by
  let u := fun p : Tree.Quad => if p.2.1 < t then
    (p.1,p.2.1,reflectLow s p.2.2.1,p.2.2.2) else p
  let v := fun p : Tree.Quad => if p.1 < t ∨ q < p.2.2.1 then
    (p.1,reflectLow s p.2.1,p.2.2) else p
  have hu : MeasurePreserving u volume volume :=
    pres_if (u := fun p : Tree.Quad => (p.1,p.2.1,reflectLow s p.2.2.1,p.2.2.2))
      ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod
      ((reflectLow_pres s).prod (MeasurePreserving.id volume)))) (P := fun p : Tree.Quad => p.2.1 < t)
      (measurableSet_lt measurable_snd.fst measurable_const) (fun _ => Iff.rfl)
  have hv : MeasurePreserving v volume volume :=
    pres_if (u := fun p : Tree.Quad => (p.1,reflectLow s p.2.1,p.2.2))
      ((MeasurePreserving.id volume).prod
      ((reflectLow_pres s).prod (MeasurePreserving.id volume)))
      (P := fun p : Tree.Quad => p.1 < t ∨ q < p.2.2.1)
      ((measurableSet_lt measurable_fst measurable_const).union
        (measurableSet_Ioi.preimage (show Measurable (fun p : Tree.Quad => p.2.2.1) by fun_prop))) (fun _ => Iff.rfl)
  have he : markQuad s t q = Prod.map (reflectLow s) (id : T → T) ∘ v ∘ u := by
    funext p
    by_cases h : p.2.1 < t <;> by_cases k : p.1 < t ∨ q < p.2.2.1 <;>
      simp [markQuad,u,v,chooseLow,h,k,lt_reflectLow hq,Prod.map_apply] <;> rfl
  rw [he]
  exact ((reflectLow_pres s).prod (MeasurePreserving.id volume)).comp (hv.comp hu)

def reflected (f : Rule) (s : I) : Rule := f ∘ markTriple s (lowerCut (flipOuter f))

#print axioms markQuad_pres
end Colouring.Continuum
