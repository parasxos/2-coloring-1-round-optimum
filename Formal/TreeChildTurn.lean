module

public import SharpReflect
public import TreeChildSpectator

@[expose] public section


/-! W03. Reflect an interval inside the residual ranks, leaving all
earlier strips and the two lower classes fixed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms

structure Turn (S : Set I) (ρ : I → I) : Prop where
  mp : MeasurePreserving ρ volume volume
  fix : ∀ x, x ∉ S → ρ x=x
  inv : Function.Involutive ρ

variable {S : Set I} {ρ : I → I}

lemma Turn.stable (d : Turn S ρ) (x : I) : ρ x ∈ S ↔ x ∈ S := by
  constructor
  · intro h
    exact by_contra fun h' => h' ((d.fix x h') ▸ h)
  intro h
  by_contra hn
  exact hn (((d.inv x).symm.trans (d.fix _ hn) : x = ρ x) ▸ h)

lemma Turn.superset (d : Turn S ρ) {A : Set I} (ha : S ⊆ A) (x : I) :
    ρ x∈A ↔ x∈A := by
  by_cases hx : x∈S
  · exact iff_of_true (ha ((d.stable x).mpr hx)) (ha hx)
  rw [d.fix x hx]

def mirror (v w : I) : I → I := reflectLow w ∘ reflectLow v ∘ reflectLow w

lemma mirror_low {w x : I} (hx : x < w) (hc : 0 < x) :
    reflectLow w x ∈ Ioo (0:I) w := ⟨reflectLow_pos w hc,(reflectLow_lt le_rfl _).mpr hx⟩

lemma mirror_mem {v w : I} (hv : v ≤ w) (x : I) :
    reflectLow w x ∈ Ioo (0:I) v ↔ (w:ℝ)-v < (x:ℝ) ∧ x<w := by
  rcases le_or_gt w x with hx|hx
  · exact iff_of_false (fun h => h.2.not_ge ((hv.trans hx).trans_eq (reflectLow_fix hx).symm))
      (fun h => hx.not_gt h.2)
  by_cases hp : 0 < x
  · rw [mem_Ioo,and_iff_right (reflectLow_pos w hp),and_iff_left hx]
    change (reflectLow w x:ℝ)<v ↔ _
    rw [reflectLow_val ⟨hp,hx⟩,sub_lt_comm]
  have hz := le_antisymm (le_of_not_gt hp) (show (0:I) ≤ x from x.2.1)
  subst x
  have hn : reflectLow w 0 = 0 := by simp [reflectLow]
  rw [hn]
  exact iff_of_false (fun h => (lt_irrefl _ h.1)) (fun h => (sub_nonneg.mpr (show (v:ℝ)≤w from hv)).not_gt h.1)

open ZPlateau Strip
variable {g : Rule} {l v : I}

lemma turn_iff (hv : (v:ℝ) ≤ Strip.L g l) (x : I) :
    reflectLow (σ l) x ∈ Ioo (0:I) v ↔ x∈H g l v := by
  have hw : q g ≤ (σ l:ℝ)-v := by unfold Strip.L at hv;linarith only [hv]
  rw [mirror_mem (show v ≤ σ l from
    show (v:ℝ)≤σ l from hv.trans (sub_le_self _ (lowerCut g).2.1))]
  exact ⟨fun h => ⟨⟨hw.trans_lt h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem turn (hv : (v:ℝ) ≤ Strip.L g l) : Turn (H g l v) (mirror v (σ l)) := by
  refine ⟨(reflectLow_pres _).comp ((reflectLow_pres _).comp (reflectLow_pres _)),?_,?_⟩
  · intro x hx
    have hu : reflectLow v (reflectLow (σ l) x) = reflectLow (σ l) x :=
      ite_eq_right (mt (turn_iff hv x).mp hx)
    simp only [mirror,Function.comp_apply,hu,reflectLow_involution _ _]
  intro x
  simp only [mirror,Function.comp_apply,reflectLow_involution _ _]

theorem mirror_val (hv : (v:ℝ) ≤ Strip.L g l) {x:I} (hx : x∈H g l v) :
    (mirror v (σ l) x:ℝ) = 2*(σ l:ℝ)-v-x := by
  have hm := (turn_iff hv x).mpr hx
  have hy : 0 < x := lt_of_le_of_lt (lowerCut g).2.1 hx.1.1
  have hw : v ≤ σ l := hv.trans (sub_le_self _ (lowerCut g).2.1)
  have he := mirror_low hm.2 hm.1
  simp only [mirror,Function.comp_apply]
  rw [reflectLow_val ⟨he.1,he.2.trans_le hw⟩,reflectLow_val hm,reflectLow_val ⟨hy,hx.1.2⟩]
  ring

#print axioms turn
#print axioms mirror_val
end Colouring.Continuum.Residual.Arms
