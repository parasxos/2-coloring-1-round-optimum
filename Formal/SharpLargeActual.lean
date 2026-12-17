module

public import SharpLargeData

@[expose] public section


/-! The three literal faces and their one-sided traces agree at a.e.
height. Ties on the graphs of the three section endpoints are null. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {g : Rule} {i j w l : I} {A A' O O' B B' : Pair → ℝ}

private theorem avoid {F : Pair → I} (h : Measurable F) :
    ∀ᵐ w : I, ∀ᵐ p : Pair, w ≠ F p := by
  have he : ∀ᵐ p : Pair × I, p.2 ≠ F p.1 := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae
      (p:=fun p : Pair × I => p.2 ≠ F p.1)
      (measurableSet_eq_fun measurable_snd (h.comp measurable_fst)).compl]
    exact Eventually.of_forall fun x => volume.ae_ne (F x)
  have mp : MeasurePreserving (Prod.swap:T → Pair × I) volume volume :=
    Measure.measurePreserving_swap
  have hx := mp.quasiMeasurePreserving.ae he
  rw [Measure.volume_eq_prod] at hx
  exact Measure.ae_ae_of_ae_prod hx

private theorem last_eq (ha : Alternating g) (hw : w < 1) (p : Pair)
    (h : w ≠ σ (outDeg g p)) : U g (p.1,p.2,w) = outgoingTrace g (σ w) p := by
  rcases le_or_gt (outDeg g p) (σ w) with e|e
  · have hh : g (p.1,p.2,w) ≠ true := by
      intro hi
      have hh := outDeg_lower ha hw hi
      have he : (w:ℝ) = 1-(outDeg g p:ℝ) := by
        linarith only [hh,show (outDeg g p:ℝ) ≤ 1-(w:ℝ) from e]
      exact h (Subtype.ext he)
    rw [U,show bits g (p.1,p.2,w)=0 from Hessian.W_false hh,sub_zero]
    exact (indicator_of_mem (show p∈{x | outDeg g x ≤ σ w} from e) (1:Pair→ℝ)).symm
  obtain ⟨z,hz,hz'⟩ := cut_low e
  rw [unitInterval.symm_symm] at hz
  have he : g (p.1,p.2,w)=true := Bool.le_iff_imp.mp (ha le_rfl le_rfl hz.le) hz'
  rw [U,show bits g (p.1,p.2,w)=1 from Hessian.W_true he,sub_self]
  exact (indicator_of_notMem (show p∉{x | outDeg g x ≤ σ w} from e.not_ge) (1:Pair→ℝ)).symm

private theorem mid_eq (ha : Alternating g) (p : Pair) (h : w ≠ threshold g p) :
    U g (p.1,w,p.2) = centralTrace g (σ w) p := by
  unfold centralTrace
  rw [unitInterval.symm_symm]
  rcases lt_or_gt_of_ne h with e|e
  · rw [U,show bits g (p.1,w,p.2)=1 from Hessian.W_true (bit_of_lt ha e),sub_self]
    exact (indicator_of_notMem (show p∉{x | threshold g x < w} from e.not_gt) (1:Pair→ℝ)).symm
  have hh : g (p.1,w,p.2) ≠ true := fun he => e.not_ge (threshold_of_bit ha he)
  rw [U,show bits g (p.1,w,p.2)=0 from Hessian.W_false hh,sub_zero]
  exact (indicator_of_mem (show p∈{x | threshold g x < w} from e) (1:Pair→ℝ)).symm

private lemma row_congr (h : A =ᵐ[volume] A') :
    row i j A =ᵐ[volume] row i j A' := by
  filter_upwards [ae_fwd h] with x hx
  exact integral_congr_ae (ae_restrict_of_ae hx)

private lemma col_congr (h : A =ᵐ[volume] A') :
    col i j A =ᵐ[volume] col i j A' := by
  filter_upwards [ae_rev h] with x hx
  exact integral_congr_ae (ae_restrict_of_ae hx)

theorem directed_congr (g : Rule) (w : I) (hA : A =ᵐ[volume] A')
    (hO : O =ᵐ[volume] O') (hB : B =ᵐ[volume] B') :
    directed g w A O B = directed g w A' O' B' := by
  let i := lowerCut (flipOuter g)
  have hl : left g w A O =ᵐ[volume] left g w A' O' := by
    filter_upwards [row_congr (i:=i) (j:=w) hA,col_congr (i:=i) (j:=w) hO,
      row_congr (i:=i) (j:=w) (hA.mul (EventuallyEq.rfl (f:=forward g w)))] with x he hf hg
    unfold left
    rw [he,hf,hg]
  have hr : right g w O B =ᵐ[volume] right g w O' B' := by
    filter_upwards [col_congr (i:=i) (j:=w) hB,row_congr (i:=i) (j:=w) hO,
      col_congr (i:=i) (j:=w) (hB.mul (EventuallyEq.rfl (f:=backward g w)))] with x he hf hg
    unfold right
    rw [he,hf,hg]
  unfold directed
  rw [integral_congr_ae (ae_restrict_of_ae hl),integral_congr_ae (ae_restrict_of_ae hr),
    integral_congr_ae (ae_restrict_of_ae (row_congr (i:=i) (j:=w) hO))]

theorem actual_trace (hg : Measurable g) (ha : Alternating g) :
    ∀ᵐ w : I, actual g w = trace g (σ w) := by
  filter_upwards [avoid (threshold_meas hg),
    avoid (unitInterval.continuous_symm.measurable.comp (outDeg_meas hg)),
    avoid (unitInterval.continuous_symm.measurable.comp (inDeg_meas hg)),
    volume.ae_ne (1:I)] with w hm hr hl hn
  have hw : w < 1 := lt_of_le_of_ne w.2.2 hn
  unfold actual trace
  rw [unitInterval.symm_symm]
  apply directed_congr
  · filter_upwards [hl] with p hp
    exact last_eq (flipOuter_alt ha) hw (p.2,p.1) hp
  · exact hm.mono fun p hp => mid_eq ha p hp
  exact hr.mono fun p hp => last_eq ha hw p hp

#print axioms actual_trace
end Colouring.Continuum.Large
