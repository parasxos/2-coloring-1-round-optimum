module

public import SharpSlice

@[expose] public section


/-!
Slicing by the least seed. The two outside collision terms have the
correct sign to discard. The other terms use the actual four shared
coordinates. Ties are harmless by taking weak minima for the upper
bound on the mean and strict minima for the lower bound on collisions.
-/

open MeasureTheory Set
open scoped unitInterval
namespace Colouring.Sharp
noncomputable section

abbrev T := I × I × I
abbrev Q := I × T

private theorem int_of_bounded {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
    exact (h x).2)

private theorem first_swap {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)] :
    MeasurePreserving (fun x : I × I × X => (x.2.1,x.1,x.2.2)) volume volume := by
  have a : MeasurePreserving (fun x : I × I × X => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have b : MeasurePreserving (fun x : (I × I) × X => ((x.1.2,x.1.1),x.2)) volume volume :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  exact volume_preserving_prodAssoc.comp (b.comp a)

private theorem reverse_three :
    MeasurePreserving (fun p : T => (p.2.2,p.2.1,p.1)) volume volume :=
  first_swap.comp (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp first_swap)

private theorem reverse_three' :
    MeasurePreserving (fun p : Q => (p.2.2.1,p.2.1,p.1,p.2.2.2)) volume volume :=
  first_swap.comp (((MeasurePreserving.id volume).prod first_swap).comp first_swap)

private theorem cycle_four :
    MeasurePreserving (fun p : Q => (p.2.2.2,p.1,p.2.1,p.2.2.1)) volume volume :=
  first_swap.comp ((MeasurePreserving.id volume).prod
    (first_swap.comp ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)))

private theorem permute {X : Type} [MeasureSpace X] {perm : X → X}
    (hperm : MeasurePreserving perm volume volume)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ x, f x) = ∫ x, f (perm x) := by
  rw [← integral_map hperm.measurable.aemeasurable hf.aestronglyMeasurable, hperm.map_eq]

private theorem slice {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {S : I → Set X} (hS : ∀ t, MeasurableSet (S t)) (b : I)
    (hs : MeasurableSet {x : I × X | x.1 ≤ b ∧ x.2 ∈ S x.1})
    {f : I × X → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ p, {x : I × X | x.1 ≤ b ∧ x.2 ∈ S x.1}.indicator f p) =
      (∫ t in Iic b, ∫ x in S t, f (t,x)) ∧
      IntegrableOn (fun t => ∫ x in S t, f (t,x)) (Iic b) volume := by
  have hi := (int_of_bounded (μ := (volume : Measure I).prod volume) hf h).indicator hs
  have he : (fun t => ∫ x, {p : I × X | p.1 ≤ b ∧ p.2 ∈ S p.1}.indicator f (t,x)) =
      (Iic b).indicator (fun t => ∫ x in S t, f (t,x)) := by
    funext t
    by_cases ht : t ≤ b
    · rw [indicator_of_mem (show t ∈ Iic b from ht), ← integral_indicator (hS t)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S t
      · exact (indicator_of_mem (show (t,x) ∈ {p : I × X | p.1 ≤ b ∧ p.2 ∈ S p.1} from
          ⟨ht,hx⟩) f).trans (indicator_of_mem hx (fun x => f (t,x))).symm
      · simp [indicator,hx]
    · simp [indicator, ht]
  constructor
  · exact (integral_prod _ hi).trans ((congrArg (fun g : I → ℝ => ∫ t, g t) he).trans
      (integral_indicator measurableSet_Iic))
  · rw [← integrable_indicator_iff measurableSet_Iic, ← he]
    exact hi.integral_prod_left

private theorem square_eq (t : I) (f : I → I → ℝ)
    (hf : Measurable (Function.uncurry f)) (h : ∀ x y, f x y ∈ Icc (0:ℝ) 1) :
    (∫ p : I × I in Ici t ×ˢ Ici t, f p.1 p.2) = square t f := by
  have he : (volume : Measure I).restrict (Ici t) = volume.restrict (Ioi t) := by
    apply Measure.restrict_congr_set
    filter_upwards [Measure.ae_ne volume t] with x hx
    exact show t ≤ x ↔ t < x from ⟨fun h => lt_of_le_of_ne h (Ne.symm hx), le_of_lt⟩
  change (∫ p : I × I, f p.1 p.2 ∂((volume : Measure I).prod volume).restrict (Ici t ×ˢ Ici t)) = _
  rw [← Measure.prod_restrict, he]
  exact integral_prod _ (int_of_bounded hf (fun p => h p.1 p.2))

private theorem cube_eq (t : I) (f : I → I → I → ℝ)
    (hf : Measurable fun p : T => f p.1 p.2.1 p.2.2)
    (h : ∀ x y z, f x y z ∈ Icc (0:ℝ) 1) :
    (∫ p : T in Ioi t ×ˢ Ioi t ×ˢ Ioi t, f p.1 p.2.1 p.2.2) = cube t f := by
  change (∫ p : T, f p.1 p.2.1 p.2.2 ∂((volume : Measure I).prod
    ((volume : Measure I).prod volume)).restrict (Ioi t ×ˢ Ioi t ×ˢ Ioi t)) = _
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    integral_prod _ (int_of_bounded hf (fun p => h p.1 p.2.1 p.2.2))]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_prod _ (int_of_bounded (hf.comp (measurable_const.prodMk measurable_id))
    (fun p => h x p.1 p.2))

private def triSet (b : I) := {p : T | p.1 ≤ b ∧ p.1 ≤ p.2.1 ∧ p.1 ≤ p.2.2}
private def quadSet (b : I) :=
  {p : Q | p.1 ≤ b ∧ p.1 < p.2.1 ∧ p.1 < p.2.2.1 ∧ p.1 < p.2.2.2}

private theorem tri_slice (b : I) {f : Rule} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ p, (triSet b).indicator f p) =
      (∫ t in Iic b, square t (fun x y => f (t,x,y))) ∧
    IntegrableOn (fun t => square t (fun x y => f (t,x,y))) (Iic b) volume := by
  have hs : MeasurableSet (triSet b) := by unfold triSet; measurability
  have he : (fun t : I => ∫ p : I × I in Ici t ×ˢ Ici t, f (t,p)) =
      (fun t => square t (fun x y => f (t,x,y))) := by
    funext t
    exact square_eq t (fun x y => f (t,x,y))
      (hf.comp (measurable_const.prodMk measurable_id)) (fun _ _ => h _)
  have hh := slice (S := fun t => Ici t ×ˢ Ici t)
    (fun _ => measurableSet_Ici.prod measurableSet_Ici) b hs hf h
  rw [he] at hh
  exact hh

private theorem quad_slice (b : I) {f : Q → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ p, (quadSet b).indicator f p) =
      (∫ t in Iic b, cube t (fun x y z => f (t,x,y,z))) ∧
    IntegrableOn (fun t => cube t (fun x y z => f (t,x,y,z))) (Iic b) volume := by
  have hs : MeasurableSet (quadSet b) := by unfold quadSet; measurability
  have he : (fun t : I => ∫ p : T in Ioi t ×ˢ Ioi t ×ˢ Ioi t, f (t,p)) =
      (fun t => cube t (fun x y z => f (t,x,y,z))) := by
    funext t
    exact cube_eq t (fun x y z => f (t,x,y,z))
      (hf.comp (measurable_const.prodMk measurable_id)) (fun _ _ _ => h _)
  have hh := slice (S := fun t => Ioi t ×ˢ Ioi t ×ˢ Ioi t)
    (fun _ => measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)) b hs hf h
  rw [he] at hh
  exact hh

def highTriple (b : I) := Ioi b ×ˢ Ioi b ×ˢ Ioi b
def highQuad (b : I) := Ioi b ×ˢ highTriple b

def pair (f : Rule) (p : Q) := f (p.1,p.2.1,p.2.2.1)*f p.2

theorem mean_split (b : I) {f : Rule} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ p in (highTriple b)ᶜ, f p) ≤ (∫ t in Iic b, meanShell f t) ∧
    IntegrableOn (meanShell f) (Iic b) volume := by
  change Measurable (show T → ℝ from f) at hf
  let g : Rule := fun p => f (p.2.1,p.1,p.2.2)
  let r : Rule := fun p => f (p.2.2,p.2.1,p.1)
  have hg : Measurable g := by unfold g; exact hf.comp (by fun_prop)
  have hr : Measurable r := by unfold r; exact hf.comp (by fun_prop)
  obtain ⟨e0,i0⟩ := tri_slice b hf h
  obtain ⟨e1,i1⟩ := tri_slice b hg (fun _ => h _)
  obtain ⟨e2,i2⟩ := tri_slice b hr (fun _ => h _)
  refine ⟨?_,(i0.add i1).add i2⟩
  have hs : MeasurableSet (triSet b) := by unfold triSet; measurability
  have hm : MeasurableSet (highTriple b) :=
    measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  let perm : T → T := fun p => (p.2.1,p.1,p.2.2)
  let rho : T → T := fun p => (p.2.2,p.2.1,p.1)
  let f₀ := (triSet b).indicator f
  let f₁ := (triSet b).indicator g ∘ perm
  let f₂ := (triSet b).indicator r ∘ rho
  have mp : MeasurePreserving perm volume volume := first_swap
  have ms : MeasurePreserving rho volume volume := reverse_three
  have i₀ : Integrable f₀ volume := (int_of_bounded hf h).indicator hs
  have i₁ : Integrable f₁ volume :=
    mp.integrable_comp_of_integrable ((int_of_bounded hg (μ := volume) (fun _ => h _)).indicator hs)
  have i₂ : Integrable f₂ volume :=
    ms.integrable_comp_of_integrable ((int_of_bounded hr (μ := volume) (fun _ => h _)).indicator hs)
  calc
    _ = ∫ p, (highTriple b)ᶜ.indicator f p := (integral_indicator hm.compl).symm
    _ ≤ ∫ p, (f₀ p + f₁ p + f₂ p) := by
      apply integral_mono ((int_of_bounded hf h).indicator hm.compl) ((i₀.add i₁).add i₂)
      rintro ⟨x,y,z⟩
      have hh := (h (x,y,z)).1
      simp only [f₀,f₁,f₂,perm,rho,g,r,Function.comp_apply,Pi.add_apply,indicator,
        highTriple,triSet,mem_compl_iff,mem_prod,mem_Ioi,mem_ofPred_eq]
      split_ifs <;> first | linarith | grind
    _ = _ := by
      change (∫ p, (f₀+f₁) p + f₂ p) = _
      rw [integral_add (i₀.add i₁) i₂]
      simp only [Pi.add_apply, integral_add i₀ i₁]
      change (∫ p, f₀ p) + (∫ p, (triSet b).indicator g (perm p)) +
        (∫ p, (triSet b).indicator r (rho p)) = _
      rw [← permute mp (hg.indicator hs), ← permute ms (hr.indicator hs), e1, e2]
      unfold f₀
      rw [e0, ← integral_add i0 i1]
      exact (integral_add (i0.add i1) i2).symm

theorem pair_bounds {f : Rule} (h : ∀ x, f x ∈ Icc (0:ℝ) 1) (p : Q) :
    pair f p ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (h _).1 (h _).1, (mul_le_of_le_one_left (h _).1 (h _).2).trans (h _).2⟩

theorem collision_split (b : I) {f : Rule} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ t in Iic b, overlapShell f t) ≤ (∫ p in (highQuad b)ᶜ, pair f p) ∧
    IntegrableOn (overlapShell f) (Iic b) volume := by
  let g : Q → ℝ := fun p => f (p.1,p.2.1,p.2.2.1)*f (p.2.2.2,p.1,p.2.1)
  let r : Q → ℝ := fun p => f (p.2.2.1,p.2.1,p.1)*f (p.2.1,p.1,p.2.2.2)
  have hg : Measurable g := by unfold g; exact (hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have hr : Measurable r := by unfold r; exact (hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have hg' (p : Q) : g p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (h _).1 (h _).1, (mul_le_of_le_one_left (h _).1 (h _).2).trans (h _).2⟩
  have hr' (p : Q) : r p ∈ Icc (0:ℝ) 1 := pair_bounds h (p.2.2.1,p.2.1,p.1,p.2.2.2)
  obtain ⟨e1,i1⟩ := quad_slice b hg hg'
  obtain ⟨e2,i2⟩ := quad_slice b hr hr'
  refine ⟨?_,i1.add i2⟩
  have hs : MeasurableSet (quadSet b) := by unfold quadSet; measurability
  have hm : MeasurableSet (highQuad b) :=
    measurableSet_Ioi.prod (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  let perm : Q → Q := fun p => (p.2.1,p.2.2.1,p.2.2.2,p.1)
  let rho : Q → Q := fun p => (p.2.2.1,p.2.1,p.1,p.2.2.2)
  let f₁ := (quadSet b).indicator g ∘ perm
  let f₂ := (quadSet b).indicator r ∘ rho
  have mp : MeasurePreserving perm volume volume := by
    have hh := cycle_four.comp (cycle_four.comp cycle_four)
    exact hh
  have ms : MeasurePreserving rho volume volume := reverse_three'
  have i₁ : Integrable f₁ volume :=
    mp.integrable_comp_of_integrable ((int_of_bounded hg (μ := volume) hg').indicator hs)
  have i₂ : Integrable f₂ volume :=
    ms.integrable_comp_of_integrable ((int_of_bounded hr (μ := volume) hr').indicator hs)
  have hi : Integrable (pair f) volume := int_of_bounded (by unfold pair; exact (hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))) (pair_bounds h)
  calc
    _ = ∫ p, (f₁ p + f₂ p) := by
      rw [integral_add i₁ i₂]
      change _ = (∫ p, (quadSet b).indicator g (perm p)) + (∫ p, (quadSet b).indicator r (rho p))
      rw [← permute mp (hg.indicator hs), ← permute ms (hr.indicator hs), e1,e2]
      exact integral_add i1 i2
    _ ≤ ∫ p, (highQuad b)ᶜ.indicator (pair f) p := by
      apply integral_mono (i₁.add i₂) (hi.indicator hm.compl)
      rintro ⟨x,y,z,w⟩
      have hh := (pair_bounds h (x,y,z,w)).1
      unfold pair at hh
      simp only [f₁,f₂,perm,rho,g,r,Function.comp_apply,Pi.add_apply,indicator,
        highQuad,highTriple,quadSet,mem_compl_iff,mem_prod,mem_Ioi,mem_ofPred_eq,pair]
      split_ifs <;> first | linarith | grind
    _ = _ := integral_indicator hm.compl

theorem reference_mass (b : I) :
    (∫ t in Iic b, (1-(t:ℝ))^2) = (1 - (1-(b:ℝ))^3)/3 := by
  let F := fun x : ℝ => -(1-x)^3/3
  have hd : ∀ x ∈ uIcc (0:ℝ) b, HasDerivAt F ((1-x)^2) x := by
    intro x _
    convert ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).pow 3).neg.div_const 3) using 1
    simp only [Pi.sub_apply]
    ring
  have hset : Icc (0:ℝ) 1 ∩ Iic (b:ℝ) = Icc 0 (b:ℝ) := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans b.2.2⟩,h.2⟩⟩
  rw [← integral_indicator measurableSet_Iic]
  change (∫ t : I, (Iic (b:ℝ)).indicator (fun x => (1-x)^2) t) = _
  rw [integral_subtype measurableSet_Icc, setIntegral_indicator measurableSet_Iic,
    hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le b.2.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1-x)^2)).intervalIntegrable _ _)]
  unfold F
  ring

theorem overlap_nonneg {f : Rule} (h : ∀ x, f x ∈ Icc (0:ℝ) 1) (t : I) :
    0 ≤ overlapShell f t := by
  unfold overlapShell cube
  apply add_nonneg <;> apply integral_nonneg <;> intro x <;>
    apply integral_nonneg <;> intro y <;> apply integral_nonneg <;> intro z <;>
      exact mul_nonneg (h _).1 (h _).1

/-- S02, integrated over all shells with minimum at most b. -/
theorem prefix_bound {f : Rule} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (halt : Compressed f) {b : I} (hb : b < 1) {β : ℝ} (hk : 9/8 ≤ β * (1-(b:ℝ))) :
    (∫ p in (highTriple b)ᶜ, f p) - (1 - (1-(b:ℝ))^3)/3 ≤
      β * ∫ p in (highQuad b)ᶜ, pair f p := by
  obtain ⟨hm,im⟩ := mean_split b hf h
  obtain ⟨hj,ij⟩ := collision_split b hf h
  have hp : 0 ≤ β := by nlinarith [unitInterval.coe_lt_one.mpr hb]
  have ix : IntegrableOn (fun t : I => (1-(t:ℝ))^2) (Iic b) volume :=
    (show Continuous (fun t : I => (1-(t:ℝ))^2) by fun_prop).continuousOn.integrableOn_compact
      isClosed_Iic.isCompact
  rw [← reference_mass]
  refine (sub_le_sub hm le_rfl).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hp)
  rw [← integral_sub im ix, ← integral_const_mul]
  apply integral_mono_ae (im.sub ix) (ij.const_mul β)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have ht' : t < 1 := lt_of_le_of_lt ht hb
  have hs := sub_pos.mpr (unitInterval.coe_lt_one.mpr ht')
  have hk' : 9/8 ≤ β * (1-(t:ℝ)) :=
    hk.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (t:ℝ) ≤ b from ht) 1) hp)
  have he := (uniform_shell hf h halt ht').1.trans (mul_le_mul_of_nonneg_right hk'
    (overlap_nonneg h t))
  simp only [Pi.sub_apply]
  exact le_of_mul_le_mul_left (by linarith only [he]) hs

end
end Colouring.Sharp
