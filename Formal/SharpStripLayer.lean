module

public import SharpStripShell

@[expose] public section


/-! A07. Exact integrated weights over the two surviving intervals.
A full low row and the reflected trace bound the cutoff from both
sides, so no truncation error enters the area identity. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l z ξ : I} {p : Blocks} {w w' : I → ℝ}

lemma band_mass (a : Selected g) : volume.real (band g) = q g-t g := massIoo a.orient

lemma exc_bd (g : Rule) : Bounded (exc g) := by
  have ha : Antitone (exc g) := fun _ _ h => measureReal_mono (fun _ hx => ⟨hx.1,h.trans_lt hx.2⟩)
  exact Bounded.unit ha.measurable (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma exc_le {r : I} (a : FlatLow g r) (hl : l ≤ r) (hz : lowerCut g < z) :
    exc g z ≤ q g-l := by
  have he : {x | x<lowerCut g ∧ z<upperTrace g x} ≤ᵐ[volume] Ioo l (lowerCut g) := by
    filter_upwards [a.flat,volume.ae_ne l] with x hx hn hh
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun h' => hz.not_ge
      (hh.2.le.trans_eq (hx (h'.trans_le hl)))) hn.symm,hh.1⟩
  exact (len_ae he).trans_eq (massIoo (hl.trans a.leL))

lemma exc_off {r : I} (a : FlatLow g r) (hz : edge g ≤ z) : exc g z = 0 := by
  have he : {x | x<lowerCut g ∧ z<upperTrace g x} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.not_ge ((show upperTrace g _ ≤ edge g from
      a.cap _ h.1).trans hz)
  rw [exc,he,measureReal_empty]

lemma μ_total (a : Endpoint f g e X s m) : (∫ ξ in band g, μ g ξ)=area (flipOuter f) := by
  have he : ∀ᵐ y:I, y < lowerCut (flipOuter g) → upperTrace (flipOuter g) y ≤ lowerCut g := by
    filter_upwards [a.dual] with y hy hl
    rw [a.right] at hl
    rw [hy,a.left]
    have hv : (upperTrace (flipOuter f) y:ℝ)-t f ≤ vm f := V_upper f hl
    exact show (upperTrace (flipOuter f) y:ℝ) ≤ q f from by
      linarith only [hv,a.active.proj.less,(lt_min_iff.mp a.vm_cap).2]
  have hz : (∫ ξ in Ioo (lowerCut g) 1, exc (flipOuter g) ξ)=0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with ξ hξ
    have hh : {y | y < lowerCut (flipOuter g) ∧ ξ < upperTrace (flipOuter g) y} ≤ᵐ[volume]
        (∅ : Set I) :=
      he.mono fun _ hy hu => False.elim (hu.2.not_ge ((hy hu.1).trans hξ.1.le))
    exact le_antisymm ((len_ae hh).trans_eq measureReal_empty) measureReal_nonneg
  have hc := a.flat.flip
  rw [← a.area_right,← all_exc hc.meas hc.alt hc.opt,split_interval (exc_int _) a.term.sel.orient
    (show lowerCut g ≤ 1 from (lowerCut g).2.2),hz,add_zero]
  rfl

lemma cutoff_bd (g : Rule) (hw : Bounded w) : Bounded (Function.uncurry (cutoff g w)) :=
  Bounded.one.indicator (measurableSet_lt
    (measurable_const.sub measurable_fst.subtype_val)
    ((measurable_const.sub ((exc_bd (flipOuter g)).meas.comp measurable_snd)).add
      (hw.meas.comp measurable_snd)))

lemma C_bd (g : Rule) (hw : Bounded w) : Bounded (C g w) :=
  row_bd (cutoff_bd g hw) _ _

lemma C_box (a : Selected g) (hw : Bounded w) (z : I) : C g w z ∈ Icc (0:ℝ) (q g-t g) := by
  refine ⟨integral_nonneg (fun _ => (ind_box _ _).1),?_⟩
  have hh : C g w z ≤ ∫ _ in band g, (1:ℝ) := setIntegral_mono_on
    ((cutoff_bd g hw).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    (integrable_const _) measurableSet_Ioo fun _ _ => (ind_box _ _).2
  rwa [setIntegral_const,smul_eq_mul,mul_one,band_mass a] at hh

lemma C_mono (g : Rule) (hw : Bounded w) (hw' : Bounded w')
    (hh : ∀ᵐ ξ, ξ ∈ band g → w ξ ≤ w' ξ) (z : I) : C g w z ≤ C g w' z := by
  apply setIntegral_mono_on_ae
    ((cutoff_bd g hw).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    ((cutoff_bd g hw').comp (measurable_const.prodMk measurable_id)).int.integrableOn measurableSet_Ioo
  filter_upwards [hh] with ξ hξ h
  have h₀ : 1-(z:ℝ)<t g-μ g ξ+w ξ → 1-(z:ℝ)<t g-μ g ξ+w' ξ :=
    fun hu => hu.trans_le (add_le_add_right (hξ h) _)
  by_cases h₁ : 1-(z:ℝ)<t g-μ g ξ+w ξ
  · simp [Function.uncurry,cutoff,h₁,h₀ h₁]
  simp [Function.uncurry,cutoff,h₁]
  exact (ind_box _ _).1

lemma C_inc (g : Rule) (hw : Bounded w) : Monotone (C g w) := by
  intro x y he
  apply setIntegral_mono_on
    ((cutoff_bd g hw).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    ((cutoff_bd g hw).comp (measurable_const.prodMk measurable_id)).int.integrableOn measurableSet_Ioo
  intro ξ _
  by_cases h₁ : 1-(x:ℝ)<t g-μ g ξ+w ξ
  · have h₂ : 1-(y:ℝ)<t g-μ g ξ+w ξ := (sub_le_sub_left (show (x:ℝ) ≤ y from he) _).trans_lt h₁
    simp [Function.uncurry,cutoff,h₁,h₂]
  simp [Function.uncurry,cutoff,h₁]
  exact (ind_box _ _).1

lemma C_zero (g : Rule) {d : ℝ} (hd : ∀ᵐ ξ, ξ ∈ band g → w ξ ≤ d)
    (hz : (z:ℝ) ≤ 1-(t g+d)) : C g w z=0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hd] with ξ hξ h
  exact indicator_of_notMem
    (show (z,ξ) ∉ {p:Pair | 1-(p.1:ℝ) < t g-μ g p.2+w p.2} from
      not_lt.mpr (by linarith only [hξ h,hz,show 0≤μ g ξ from measureReal_nonneg] :
        t g-μ g ξ+w ξ ≤ 1-(z:ℝ))) _

#print axioms μ_total
end Colouring.Continuum.Strip
