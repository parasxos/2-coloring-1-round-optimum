module

public import TreeSpikeReset
public import TreeSpikePin
public import StrictStripeIntegral

@[expose] public section


/-! A09. Integrate the triangular floor in the reset rule, without
requiring monotonicity of that rule on any of the changed sections. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

variable {f g h : Rule} {e X s m x y r w : I}

private lemma triangle_integral (hr : r ≤ y) :
    (∫ z in Ioc (σ y) 1, min (r:ℝ) (1-(z:ℝ))) = (r:ℝ)*((y:ℝ)-r/2) := by
  let G := fun z : I => min (r:ℝ) (1-(z:ℝ))
  have hi : Integrable G volume := (integrable_const _).inf
    ((integrable_const _).sub Stripe.id_bd.int)
  have he : σ y ≤ σ r := unitInterval.symm_le_symm.mpr hr
  have ha : σ r ≤ 1 := (σ r).2.2
  have hl : (∫ z in Ioc (σ y) (σ r), G z) = ((σ r:ℝ)-(σ y:ℝ))*(r:ℝ) := by
    rw [← Tree.len he,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    exact min_eq_left (by
      change (r:ℝ) ≤ 1-(z:ℝ)
      linarith only [show (z:ℝ) ≤ 1-(r:ℝ) from hz.2])
  have hu : (∫ z in Ioc (σ r) 1, G z) = ((1:I):ℝ)-(σ r:ℝ)-
      ((((1:I):ℝ)^2-(σ r:ℝ)^2)/2) := by
    have hh : (∫ z in Ioc (σ r) 1, G z) = ∫ z in Ioc (σ r) 1, 1-(z:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      exact min_eq_right (by linarith only [show 1-(r:ℝ)<(z:ℝ) from hz.1])
    rw [hh,integral_sub (integrable_const _) Stripe.id_bd.int.integrableOn,
      setIntegral_const,smul_eq_mul,mul_one,Tree.len ha,Stripe.id_window ha]
  change (∫ z in Ioc (σ y) 1, G z) = _
  rw [← Ioc_union_Ioc_eq_Ioc he ha,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hi.integrableOn hi.integrableOn,hl,hu]
  rw [show (σ r:ℝ)=1-(r:ℝ) from rfl,show (σ y:ℝ)=1-(y:ℝ) from rfl,show ((1:I):ℝ)=1 from rfl]
  ring

lemma SpikeTriangle.lower (hT : SpikeTriangle g h (r:ℝ)) :
    ∀ᵐ w : I, q g+0.008 < (w:ℝ) → ∀ᵐ z : I, lowerCut g < z →
      min (r:ℝ) (1-(z:ℝ)) ≤ D h w z := by
  unfold SpikeTriangle at hT
  rw [Measure.volume_eq_prod] at hT
  filter_upwards [Measure.ae_ae_of_ae_prod hT] with w hw l
  rw [Measure.volume_eq_prod] at hw
  filter_upwards [Measure.ae_ae_of_ae_prod hw] with z hz ht
  have he : Ioi (max z (σ r)) ≤ᵐ[volume] {a : I | h (w,z,a) = true} := by
    filter_upwards [hz] with a ha hu
    exact ha l ht (max_lt_iff.mp hu).1 (max_lt_iff.mp hu).2
  have hv := len_ae he
  rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (max z (σ r)).2.2)] at hv
  refine le_trans ?_ hv
  rcases le_total z (σ r) with h'|h'
  · rw [max_eq_right h']
    change _ ≤ 1-(1-(r:ℝ))
    rw [sub_sub_cancel]
    exact min_le_left _ _
  rw [max_eq_left h']
  exact min_le_right _ _

lemma triangle_charge (hh : Measurable h) (ha : Alternating g)
    (hy : r ≤ outDeg g (x,w)) (hq : lowerCut g ≤ σ (outDeg g (x,w)))
    (hw : ∀ᵐ z, h (x,w,z) = g (x,w,z))
    (ht : ∀ᵐ z, lowerCut g < z → min (r:ℝ) (1-(z:ℝ)) ≤ D h w z) :
    (r:ℝ)*((outDeg g (x,w):ℝ)-r/2) ≤ Hessian.charge h x w := by
  let y := outDeg g (x,w)
  let G := fun z => W h x w z * D h w z
  have hg : Integrable G volume := (((Collapse.bbits hh).comp
    (show Measurable (fun z : I => (x,w,z)) by fun_prop)).mul
    ((D_bd hh).comp (show Measurable (fun z : I => (w,z)) by fun_prop))).int
  have hi : Integrable (fun z : I => min (r:ℝ) (1-(z:ℝ))) volume :=
    (integrable_const _).inf ((integrable_const _).sub Stripe.id_bd.int)
  rw [← triangle_integral hy]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc (σ y) 1) hg (Eventually.of_forall
    fun _ => mul_nonneg (bits_bounds _ _).1 (outDeg _ _).2.1))
  refine setIntegral_mono_on_ae hi.integrableOn hg.integrableOn measurableSet_Ioc ?_
  filter_upwards [hw,ht] with z hz hz' l
  have hb : h (x,w,z) = true := hz.trans (bit_of_out_tail ha (w:=z) l.1)
  rw [W_one hb,one_mul]
  exact hz' (hq.trans_lt l.1)

end Colouring.Continuum
