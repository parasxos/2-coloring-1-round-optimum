module

public import StrictMatchTrace
public import LargeCharge

@[expose] public section


/-! K05. For a.e. shell height each literal face agrees in measure with its one-sided cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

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
    (h : w ≠ σ (outDeg g p)) : Large.U g (p.1,p.2,w) = outgoingTrace g (σ w) p := by
  rcases le_or_gt (outDeg g p) (σ w) with e|e
  · have hh : g (p.1,p.2,w) ≠ true := by
      intro hi
      have hh := outDeg_lower ha hw hi
      have he : (w:ℝ) = 1-(outDeg g p:ℝ) := by
        linarith only [hh,show (outDeg g p:ℝ) ≤ 1-(w:ℝ) from e]
      exact h (Subtype.ext he)
    rw [Large.U,show bits g (p.1,p.2,w)=0 from Hessian.W_false hh,sub_zero]
    exact (indicator_of_mem (show p∈{x | outDeg g x ≤ σ w} from e) (1:Pair→ℝ)).symm
  obtain ⟨z,hz,hz'⟩ := cut_low e
  rw [unitInterval.symm_symm] at hz
  have he : g (p.1,p.2,w)=true := Bool.le_iff_imp.mp (ha le_rfl le_rfl hz.le) hz'
  rw [Large.U,show bits g (p.1,p.2,w)=1 from Hessian.W_true he,sub_self]
  exact (indicator_of_notMem (show p∉{x | outDeg g x ≤ σ w} from e.not_ge) (1:Pair→ℝ)).symm

private theorem mid_eq (ha : Alternating g) (p : Pair) (h : w ≠ threshold g p) :
    Large.U g (p.1,w,p.2) = centralTrace g (σ w) p := by
  unfold centralTrace
  rw [unitInterval.symm_symm]
  rcases lt_or_gt_of_ne h with e|e
  · rw [Large.U,show bits g (p.1,w,p.2)=1 from Hessian.W_true (bit_of_lt ha e),sub_self]
    exact (indicator_of_notMem (show p∉{x | threshold g x < w} from e.not_gt) (1:Pair→ℝ)).symm
  have hh : g (p.1,w,p.2) ≠ true := fun he => e.not_ge (threshold_of_bit ha he)
  rw [Large.U,show bits g (p.1,w,p.2)=0 from Hessian.W_false hh,sub_zero]
  exact (indicator_of_mem (show p∈{x | threshold g x < w} from e) (1:Pair→ℝ)).symm


private lemma plane_ae {A B:Slice} (h:A =ᵐ[volume] B) :
    plane i j A=plane i j B := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_fwd h)] with x hx
  exact integral_congr_ae (ae_restrict_of_ae hx)

lemma three_trace (hg:Measurable g) (ha:Alternating g) :
    ∀ᵐ w:I, face₃ (small g) (Large.U g) w =
      ∫ y in domain g (σ w), rr g (σ w) y+ri g (σ w) y+ck g (σ w) y := by
  filter_upwards [avoid (threshold_meas hg),
    avoid (unitInterval.continuous_symm.measurable.comp (outDeg_meas hg)),
    avoid (unitInterval.continuous_symm.measurable.comp (inDeg_meas hg)),
    volume.ae_ne (1:I)] with w hm hr hl hn
  have hw : w < 1 := lt_of_le_of_ne w.2.2 hn
  have h₁ : fst₃ g w =ᵐ[volume] incomingTrace g (σ w) := by
    filter_upwards [hl] with p hp
    exact last_eq (flipOuter_alt ha) hw (p.2,p.1) hp
  have h₂ : mid₃ g w =ᵐ[volume] centralTrace g (σ w) := hm.mono fun p hp => mid_eq ha p hp
  have h₃ : end₃ g w =ᵐ[volume] outgoingTrace g (σ w) := hr.mono fun p hp => last_eq ha hw p hp
  have i₁ := (row_bd (incoming_bd hg (σ w)) (small g) w).int
  have i₂ := (row_bd (central_bd hg (σ w)) (small g) w).int
  have i₃ := (col_bd (outgoing_bd hg (σ w)) (small g) w).int
  erw [split_M hg,plane_ae h₁,plane_ae h₂,plane_ae h₃,plane_col (outgoing_bd hg (σ w)),
    domain,rr,ri,ck,unitInterval.symm_symm,
    integral_add (i₂.add i₁).integrableOn i₃.integrableOn,
    integral_add i₂.integrableOn i₁.integrableOn]
  unfold plane;ring

def facePrice (g:Rule) (r w:I) := actual g w+(r:ℝ)*face₃ (small g) (Large.U g) w

lemma face_integrable (hg:Measurable g) (r:I) : Integrable (facePrice g r) volume :=
  (actual_int hg).add ((three_bd hg).int.const_mul _)

lemma face_trace (hg:Measurable g) (ha:Alternating g) (r:I) :
    ∀ᵐ w:I,facePrice g r w=billTrace g r (σ w) := by
  filter_upwards [actual_trace hg ha,three_trace hg ha] with w hw hv
  have i := (((row_bd (central_bd hg (σ w)) (small g) w).int.add
    (row_bd (incoming_bd hg (σ w)) (small g) w).int).add
      (col_bd (outgoing_bd hg (σ w)) (small g) w).int)
  rw [facePrice,hw,hv,Large.total_eq hg,←integral_const_mul]
  have hi : IntegrableOn (fun y => (r:ℝ)*(rr g (σ w) y+ri g (σ w) y+ck g (σ w) y)) (domain g (σ w)) volume := by
    rw [domain,unitInterval.symm_symm]
    simp only [rr,ri,ck,unitInterval.symm_symm]
    exact (i.const_mul (r:ℝ)).integrableOn
  exact (integral_add (total_bd hg _).int.integrableOn hi).symm

#print axioms face_trace

end Colouring.Continuum.Residual.Arms.Step

