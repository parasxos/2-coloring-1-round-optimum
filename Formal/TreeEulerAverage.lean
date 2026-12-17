module

public import TreeEulerLow
public import SharpEulerColumns

@[expose] public section


/-! R10. The integral of the cube correction is paid entirely on the
low arm. The average defect on the other arm appears with one sign. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

lemma column_average {F : Pair → ℝ} {G : I → ℝ} {S : Set I} (hg : Selected g)
    (hs : MeasurableSet S) (hf : Bounded F) (hb : Bounded G)
    (he : ∀ᵐ v : Pair, v.1∈S → v.2∈Strip.band g → F v ≤ G v.1) :
    (∫ v in S ×ˢ Strip.band g, F v) ≤ Large.gap g*∫ x in S, G x := by
  have hw := hb.comp (show Measurable (Prod.fst:Pair→I) from measurable_fst)
  have ht := setIntegral_mono_on_ae hf.int.integrableOn hw.int.integrableOn
    (hs.prod measurableSet_Ioo) (he.mono fun _ hv hm => hv hm.1 hm.2)
  rw [Measure.volume_eq_prod,setIntegral_prod _ hw.int.integrableOn] at ht
  simp only [setIntegral_const,smul_eq_mul,band_mass hg,integral_const_mul] at ht
  exact ht

include a c
lemma low_average (hα : height g l+Large.gap g ≤ α g l) (hd : 2*Large.gap g ≤ β g l)
    (b : FlatLow f (lowerCut (flipOuter f))) :
    (∫ v in arm g l ×ˢ Strip.band g, column g h l v) +
      (∫ v in Strip.band g ×ˢ Strip.band g, cube g h l v) ≤
      Large.gap g*(β g l*(2*Large.gap g*(height g l+Large.gap g))+armRate g l*Arms.E g l) := by
  have hh := c.blocks.meas
  have h₁ := column_bd g l hh
  have h₂ := (Bounded.const (tariff g l)).mul (omitB_bd g hh)
  have h₃ := (Bounded.const (α g l)).sub (nA_bd a.flat.meas l)
  have h₄ := (Bounded.const (armRate g l)).mul h₃
  have he := column_average a.term.sel (Arms.H_meas _ _ _)
    (h₁.add h₂) ((Bounded.const _).add h₄) (low_column a b c hα hd)
  rw [integral_add h₁.int.integrableOn h₂.int.integrableOn,integral_const_mul,
    integral_add (integrable_const _) h₄.int.integrableOn,setIntegral_const,smul_eq_mul,
    integral_const_mul,Arms.slack a c,Arms.H_mass (Arms.β_pos a c).le (Arms.β_cap g l)] at he
  exact (add_le_add_right (cube_allowance a c) _).trans he

lemma high_size :
    volume.real (Strip.J g l \ arm g l) = u g+height g l-β g l := by
  rw [measureReal_sdiff (Arms.H_J _ _ _) (Arms.H_meas _ _ _),
    arm_mass a c,← height_id]
  exact congrArg (· - β g l) (massIoo (child_gap a c.blocks).1.le)

lemma raw_ell_nn (hd : 2*Large.gap g ≤ β g l) : 0 ≤ Euler.rawEll (Large.gap g) (height g l) (β g l) := by
  unfold Euler.rawEll
  have hz : 0 < Large.gap g := lt_trans (show 0 < bCut f from a.active.bpos) c.width
  exact le_min c.pos.le (mul_nonneg (add_nonneg c.pos.le hz.le) (sub_nonneg.mpr
    ((div_le_one (Arms.β_pos a c)).mpr (max_le c.right.le hd))))

#print axioms low_average
end Colouring.Continuum.Residual.Mark
