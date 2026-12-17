module

public import Mathlib

@[expose] public section


/-!
Direct evaluation of the nested tree construction on iid uniform seeds.
Track the mass of ones and of adjacent ones on active cubes, without
dividing by the active length. Both quantities are Lebesgue measures.
-/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

abbrev Triple := I × I × I
abbrev Quad := I × I × I × I
abbrev Event := Set Triple

def seg (b : I) := Ioc (0 : I) b
def cube (b : I) := seg b ×ˢ seg b ×ˢ seg b
def box (b : I) := seg b ×ˢ cube b
def left (p : Quad) : Triple := (p.1, p.2.1, p.2.2.1)
def both (f : Event) : Set Quad := left ⁻¹' f ∩ Prod.snd ⁻¹' f
def M (f : Event) := volume.real f
def J (f : Event) := volume.real (both f)

lemma seg_meas (b : I) : MeasurableSet (seg b) := measurableSet_Ioc
lemma cube_meas (b : I) : MeasurableSet (cube b) :=
  (seg_meas b).prod ((seg_meas b).prod (seg_meas b))
lemma box_meas (b : I) : MeasurableSet (box b) := (seg_meas b).prod (cube_meas b)
lemma left_meas : Measurable left := by unfold left; fun_prop
lemma both_meas {f : Event} (hf : MeasurableSet f) : MeasurableSet (both f) :=
  (hf.preimage left_meas).inter (hf.preimage measurable_snd)

lemma vprod {α β : Type} [MeasureSpace α] [MeasureSpace β] [SFinite (volume : Measure β)]
    (s : Set α) (t : Set β) :
    volume.real (s ×ˢ t) = volume.real s * volume.real t :=
  measureReal_prod_prod (μ := volume) (ν := volume) s t

lemma len {a b : I} (h : a ≤ b) : volume.real (Ioc a b) = (b:ℝ) - a := by
  rw [measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma seg_len (b : I) : volume.real (seg b) = b := by
  unfold seg
  rw [len (show (0:I) ≤ b from b.2.1)]
  simp

lemma cube_len (b : I) : volume.real (cube b) = (b:ℝ)^3 := by
  rw [cube, vprod, vprod, seg_len]
  ring

lemma box_len (b : I) : volume.real (box b) = (b:ℝ)^4 := by
  rw [box, vprod, seg_len, cube_len]
  ring

lemma both_sub {f : Event} {b : I} (h : f ⊆ cube b) : both f ⊆ box b :=
  fun _ hp => ⟨(h hp.1).1, h hp.2⟩

lemma mass_bounds {f : Event} {b : I} (h : f ⊆ cube b) :
    0 ≤ M f ∧ M f ≤ (b:ℝ)^3 ∧ 0 ≤ J f ∧ J f ≤ (b:ℝ)^4 := by
  rw [← cube_len, ← box_len]
  exact ⟨measureReal_nonneg, measureReal_mono h, measureReal_nonneg, measureReal_mono (both_sub h)⟩

def flip (b : I) (f : Event) := cube b \ f
lemma flip_meas (b : I) {f : Event} (hf : MeasurableSet f) : MeasurableSet (flip b f) :=
  (cube_meas b).diff hf
lemma flip_sub (b : I) (f : Event) : flip b f ⊆ cube b := sdiff_subset

lemma flip_M {b : I} {f : Event} (hf : MeasurableSet f) (h : f ⊆ cube b) :
    M (flip b f) = (b:ℝ)^3 - M f := by
  rw [M, flip, measureReal_sdiff h hf, cube_len, M]

def rot (x : Quad) : Quad := (x.2.2.2, left x)

lemma rot_pres : MeasurePreserving rot volume volume := by
  have a : MeasurePreserving (fun x : Quad => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have b : MeasurePreserving (fun x : (I × I) × I × I => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have c : MeasurePreserving (fun x : ((I × I) × I) × I => (x.2,x.1)) volume volume :=
    Measure.measurePreserving_swap
  have d : MeasurePreserving (fun x : I × (I × I) × I => (x.1,x.2.1.1,x.2.1.2,x.2.2))
      volume volume := (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  exact d.comp (c.comp (b.comp a))

lemma flip_J {b : I} {f : Event} (hf : MeasurableSet f) (h : f ⊆ cube b) :
    J (flip b f) = (b:ℝ)^4 - 2 * b * M f + J f := by
  let A := seg b ×ˢ f
  let B := rot ⁻¹' A
  have ha : MeasurableSet A := (seg_meas b).prod hf
  have hu : A ∪ B ⊆ box b := by
    rintro ⟨x,y,z,w⟩ (⟨hx,hf'⟩|⟨hw,hf'⟩)
    · exact ⟨hx,h hf'⟩
    · exact ⟨(h hf').1,(h hf').2.1,(h hf').2.2,hw⟩
  have hi : B ∩ A = both f := by
    ext ⟨x,y,z,w⟩
    exact ⟨fun hp => ⟨hp.1.2, hp.2.2⟩, fun hp =>
      ⟨⟨(h hp.2).2.2, hp.1⟩, ⟨(h hp.1).1,hp.2⟩⟩⟩
  have hd : both (flip b f) = box b \ (A ∪ B) := by
    ext ⟨x,y,z,w⟩
    simp only [both, flip, box, A, B, mem_inter_iff, mem_preimage, rot, left,
      mem_sdiff, mem_union, cube, mem_prod]
    tauto
  have hi' := measureReal_union_add_inter (μ := volume) (s := B) ha
  have hb : volume.real B = volume.real A :=
    rot_pres.measureReal_preimage ha.nullMeasurableSet
  rw [hi, union_comm, hb] at hi'
  have ht : volume.real A = b * M f := by rw [show A = seg b ×ˢ f from rfl, vprod, seg_len, M]
  rw [J, hd, measureReal_sdiff hu (ha.union (ha.preimage rot_pres.measurable)), box_len, J]
  linarith

end Colouring.Tree
