module

public import SharpSupportLift

@[expose] public section


/-! W03. Constancy on both faces from the full density test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}

open Half ZPlateau Large
variable {f g:Rule} {l v w e X s m:I} {p:Blocks} {n:ℕ} {r:ℝ}

private lemma trace_mono (hg:Measurable g) (ha:Alternating g) (i l:I) :
    Monotone (col i (σ l) (outgoingTrace g l)) := by
  intro x y hxy
  apply setIntegral_mono_on
    ((outgoing_bd hg l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    ((outgoing_bd hg l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    measurableSet_Ioo
  intro z _
  have he : outDeg g (z,y)≤outDeg g (z,x) := mass_mono fun _ => ha le_rfl hxy le_rfl
  by_cases h : outDeg g (z,x)≤l
  · simp [outgoingTrace,h,he.trans h]
  simpa only [outgoingTrace,id_eq,indicator_of_notMem
    (show (z,x)∉{p | outDeg g p≤l} from h)] using
    (show 0≤outgoingTrace g l (z,y) from (ind_box _ _).1)

private lemma trace_unit (hg:Measurable g) (i l x:I) :
    |col i (σ l) (outgoingTrace g l) x| ≤ 1 := by
  have hh : col i (σ l) (outgoingTrace g l) x ≤ ∫ _ in Ioo i (σ l), (1:ℝ) :=
    setIntegral_mono_on ((outgoing_bd hg l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
      (integrable_const _) measurableSet_Ioo fun _ _ => (ind_box _ _).2
  rw [setIntegral_const,smul_eq_mul,mul_one] at hh
  rw [abs_of_nonneg (show 0≤col i (σ l) (outgoingTrace g l) x from
    integral_nonneg (fun _ => (ind_box _ _).1))]
  exact hh.trans measureReal_le_one

theorem constant (a: Endpoint f g e X s m) (_b:FlatLow f (lowerCut (flipOuter f)))
    (c:Frame f g h l p n) (u₁:Phase g h l r) (hv:(v:ℝ)=r) (hw:σ l<w)
    (hquad : ∀ F t, Shift g l w r F t → 0 ≤ (u g*t - (∫ x in H g l r,F x*kLength g l x))*
      ((u g-Large.gap g)*t - (∫ x in H g l r,F x*P₀ g l (mirror v (σ l) x))) +
      u g*(height g l + ((w:ℝ)-(σ l:ℝ)))*t^2) :
    ∃ P T, ∀ᵐ x, x∈H g l r → P₀ g l x=P ∧ kLength g l x=T := by
  subst r
  let φ := reflectLow (σ l)
  let ρ := mirror v (σ l)
  let T := fun i=>kLength g l (φ i)
  let P := fun i=>P₀ g l (ρ (φ i))
  have mh := (turn u₁.size).mp.measurable
  have ht := (col_bd (outgoing_bd a.flat.meas l) (lowerCut g) (σ l)).meas
  have hp := ((P_bd a.flat.meas l).meas.comp mh)
  have he (i:I) (hi:i∈Ioo (0:I) v) : φ i∈H g l v :=
    (turn_iff u₁.size _).mp (by rwa [show reflectLow (σ l) (φ i)=i from reflectLow_involution _ _])
  have ha : AntitoneOn φ (Ioo (0:I) v) := by
    have hl : v≤σ l := u₁.size.trans (sub_le_self _ (lowerCut g).2.1)
    intro x hx y hy hxy
    change (reflectLow (σ l) y:ℝ)≤reflectLow (σ l) x
    rw [reflectLow_val ⟨hy.1,hy.2.trans_le hl⟩,reflectLow_val ⟨hx.1,hx.2.trans_le hl⟩]
    exact sub_le_sub_left (show (x:ℝ)≤y from hxy) _
  have hr : MonotoneOn P (Ioo (0:I) v) := by
    intro x hx y hy hxy
    apply trace_mono (flipOuter_meas a.flat.meas) (flipOuter_alt a.flat.alt) (lowerCut g) l
    change (mirror v (σ l) (φ x):ℝ)≤ mirror v (σ l) (φ y)
    rw [mirror_val u₁.size (he x hx),mirror_val u₁.size (he y hy)]
    exact sub_le_sub_left (show (φ y:ℝ)≤φ x from ha hx hy hxy) _
  have hk : AntitoneOn T (Ioo (0:I) v) :=
    fun _ hx _ hy hxy => trace_mono a.flat.meas a.flat.alt (lowerCut g) l (ha hx hy hxy)
  have hc : ∀ i∈Ioo (0:I) v,P i=P (mid v) ∧ T i=T (mid v) := by
    apply both_constant (d:=u g) (a:=u g-Large.gap g)
      (k:=u g*(height g l+((w:ℝ)-σ l))) (show 0<v from u₁.pos)
      (hp.comp (reflectLow_meas _)) (fun _ => trace_unit (flipOuter_meas a.flat.meas) _ _ _)
      (ht.comp (reflectLow_meas _)) (fun _ => trace_unit a.flat.meas _ _ _)
      _ _ hr hk
    · intro F hb hs
      have hh := hquad _ _ (lift_shift u₁.size hw hb hs)
      rw [apply_lift u₁.size hb hs (kLength g l) ht,
        apply_lift u₁.size hb hs (fun y=>P₀ g l (ρ y)) hp] at hh
      exact hh
    · refine ⟨cols g l,?_,fun i hi => i_rows a.flat.meas a.flat.alt
        (((turn u₁.size).stable (φ i)).mpr (he i hi)).1.2⟩
      have hh := c.right
      unfold β at hh
      linarith only [hh,height_id g l]
    refine ⟨rows g l,?_,fun i hi => k_rows a.flat.meas a.flat.alt (he i hi).1.2⟩
    have hh := c.left
    unfold α at hh
    linarith only [hh,height_id g l]
  refine ⟨P (mid v),T (mid v),?_⟩
  filter_upwards with x hx
  have h₁ := (hc _ ((turn_iff u₁.size _).mpr (((turn u₁.size).stable x).mpr hx))).1
  have h₂ := (hc _ ((turn_iff u₁.size _).mpr hx)).2
  simpa only [P,T,φ,ρ,reflectLow_involution _ _,(turn u₁.size).inv x] using And.intro h₁ h₂

#print axioms constant
end Colouring.Continuum.Residual.Arms
