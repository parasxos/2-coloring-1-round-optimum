module

public import SharpLargePins

@[expose] public section


/-! A12. The two degree tests for high pairs, in the unmodified optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip Hessian

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f)))

include a
lemma price_high : ∀ᵐ x:I, ∀ y:I, y<1 → N g x y ≤ 1-q g+exc g x := by
  filter_upwards [ae_rev (Terminal.graph_null (upperTrace_mono a.flat.alt).measurable)]
    with x hx y hy
  have hh : {r | g (r,x,y)=true} ≤ᵐ[volume]
      Ici (lowerCut g) ∪ {r | r<lowerCut g ∧ x<upperTrace g r} := by
    filter_upwards [hx] with r hr h
    rcases le_or_gt (lowerCut g) r with h'|h'
    · exact Or.inl h'
    exact Or.inr ⟨h',lt_of_le_of_ne
      ((threshold_of_bit a.flat.alt h).trans (threshold_le_upperTrace _ _ hy)) hr⟩
  have hh' := (len_ae hh).trans (measureReal_union_le _ _)
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2)] at hh'
  exact hh'

lemma high_degree : ∀ᵐ p:Pair, edge g < p.1 → p.2 < lowerCut g →
    1-q g ≤ D g p.1 p.2 := by
  filter_upwards [ae_after (high_fill a)] with p hp hx hy
  have hu : 1-q g < (p.1:ℝ) :=
    (sub_le_sub_left (show t g ≤ q g from a.term.sel.orient) 1).trans_lt hx
  have hs : Ioi (lowerCut g) ≤ᵐ[volume] {x | g (p.1,p.2,x)=true} :=
    hp.mono fun _ h hz => h hu hy hz
  have hh := len_ae hs
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2)] at hh

include b
lemma low_degree : ∀ᵐ p:Pair, lowerCut (flipOuter g) < p.2 → D g p.1 p.2 ≤ 1-t g := by
  filter_upwards [ae_after (OneFlat.low_vanish a b)] with p hp hy
  have hs : {x | g (p.1,p.2,x)=true} ≤ᵐ[volume] Ici (lowerCut (flipOuter g)) :=
    hp.mono fun _ h hz => le_of_not_gt (fun he => h hy he hz)
  have hh := len_ae hs
  rwa [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)] at hh

lemma degree_full : ∀ᵐ p:Pair, N g p.1 p.2 < t g → 1-t g ≤ D g p.1 p.2 := by
  filter_upwards [ae_after a.term.sel.response,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (low_degree a b))]
    with p hp hd hn
  have hs : Ioi (lowerCut (flipOuter g)) ≤ᵐ[volume] {x | g (p.1,p.2,x)=true} := by
    filter_upwards [hp,hd] with x hx hx' hy
    refine hx.mpr ?_
    change N g p.1 p.2+D g p.2 x < 1
    linarith only [hn,hx' hy]
  have hh := len_ae hs
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)] at hh

/- A false bit at a fixed first rank bounds the entire incoming degree. -/
omit a b in
lemma N_upper (ha : Alternating g) {x : I} (h : g (x,y,z) ≠ true) :
    N g y z ≤ 1-(x:ℝ) := by
  have hs : {i | g (i,y,z)=true} ⊆ Ioi x :=
    fun _ hi => lt_of_not_ge (fun he => h (Bool.le_iff_imp.mp (ha he le_rfl le_rfl) hi))
  have hh := measureReal_mono (μ:=volume) hs
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at hh

#print axioms degree_full
end Colouring.Continuum.Large
