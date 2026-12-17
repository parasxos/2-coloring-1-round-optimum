module

public import StripReady
public import SharpStripWeights

@[expose] public section


/-! A07. Charge the marker's intermediate action at the same time
as the right action. The cutoff is integrated on its actual support. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Marker
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y ξ : I} {p : Blocks}
variable (a : Marker) (c : Endpoint f g e X s m) (b : Prefix f g h l p)

private lemma K_nonneg (z : Pair) : 0 ≤ a.K₀ z := by
  rcases a.br.bit z with he|he <;> simp [K₀,he]

private lemma cross_bd (g : Rule) (y : I) :
    Bounded (fun v:Pair => a.K₀ (v.1,y)*cutoff g (a.w g) v.1 v.2) :=
  (a.Kb.comp (measurable_fst.prodMk measurable_const)).mul (cutoff_bd g (a.wb g))

include c b
private lemma cross_one (hR : 1-q g ≤ Stripe.col (a.single g l).right y)
    (hξ : ξ∈band g) (hL : 1-t g+μ g ξ-a.w g ξ ≤ Stripe.row a.left ξ) :
    (∫ z in J g l, a.K₀ (z,y))*a.center (y,ξ) + a.cCost g l (y,ξ) ≤
      ∫ z in J g l, a.K₀ (z,y)*cutoff g (a.w g) z ξ := by
  have hk : Bounded (fun z => a.K₀ (z,y)) := a.Kb.comp (measurable_id.prodMk measurable_const)
  have hc : Bounded (fun z => cutoff g (a.w g) z ξ) :=
    (cutoff_bd g (a.wb g)).comp (measurable_id.prodMk measurable_const)
  unfold cCost
  rcases a.bc.bit (y,ξ) with he|he
  · rw [he,mul_zero,zero_mul,zero_add]
    exact integral_nonneg fun z => mul_nonneg (a.K_nonneg _) (ind_box _ _).1
  have hh : (∫ z in J g l, a.K₀ (z,y)+cutoff g (a.w g) z ξ-1) ≤
      ∫ z in J g l, a.K₀ (z,y)*cutoff g (a.w g) z ξ := by
    refine setIntegral_mono_on ((hk.add hc).sub (Bounded.const _)).int.integrableOn
      (hk.mul hc).int.integrableOn measurableSet_Ioo ?_
    intro z _
    have hu : cutoff g (a.w g) z ξ ≤ 1 := (ind_box _ _).2
    rcases a.br.bit (z,y) with h|h <;> simp [K₀,h]
    linarith
  rw [integral_sub (hk.add hc).int.integrableOn (integrable_const _),
    integral_add hk.int.integrableOn hc.int.integrableOn,setIntegral_const,smul_eq_mul,mul_one,j_mass c b,
    section_length c b hξ (a.wrange c.term.sel ξ),L,unitInterval.coe_symm_eq] at hh
  rw [he,mul_one,one_mul]
  linarith only [hh,hR,hL]

private lemma cross_bill (d : a.Ready g l) (_hy : y ∈ J g l)
    (hR : 1-q g ≤ Stripe.col (a.single g l).right y) :
    (∫ z in J g l, a.K₀ (z,y))*(∫ ξ in band g, a.center (y,ξ))+
        (∫ ξ in band g, a.cCost g l (y,ξ)) ≤
      ∫ z in J g l, a.K₀ (z,y)*C g (a.w g) z := by
  have hi : Integrable (fun v:Pair => a.K₀ (v.1,y)*cutoff g (a.w g) v.1 v.2)
      ((volume.restrict (J g l)).prod (volume.restrict (band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (a.cross_bd g y).int.integrableOn
  have hc : Bounded (fun ξ => a.center (y,ξ)) := a.bc.bd.comp (measurable_const.prodMk measurable_id)
  have hd : Bounded (fun ξ => a.cCost g l (y,ξ)) := (a.cb g l).comp
    (measurable_const.prodMk measurable_id)
  rw [← integral_const_mul,← integral_add (hc.int.const_mul _).integrableOn hd.int.integrableOn]
  unfold C
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f:=fun z ξ => a.K₀ (z,y)*cutoff g (a.w g) z ξ) hi]
  apply setIntegral_mono_on_ae ((hc.int.const_mul _).add hd.int).integrableOn
    hi.integral_prod_right measurableSet_Ioo
  exact d.bandL.mono fun _ h hξ => a.cross_one c b hR hξ (h hξ)

theorem k_part (d : a.Ready g l) :
    ∀ᵐ y, y∈J g l → (∫ z in J g l, a.rCost h (z,y))+(∫ ξ in band g, a.cCost g l (y,ξ))
      ≤ a.kPart g l y := by
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume := Measure.measurePreserving_swap
  have hp := mp.quasiMeasurePreserving.ae (b.price c)
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [d.colR,d.oldC,Measure.ae_ae_of_ae_prod hp] with y hy hc hp h₀
  have he := hc h₀
  rw [a.rRow c b,L,unitInterval.coe_symm_eq] at he
  have hk : Bounded (fun z => a.K₀ (z,y)) := a.Kb.comp (measurable_id.prodMk measurable_const)
  have h₁ := hk.mul ((last_bd g (a.wb g)).sub (Bounded.const (row (lowerCut g) (σ l) a.O y)))
  have h₂ := hk.mul (Bounded.const (∫ ξ in band g, a.center (y,ξ)))
  have h₃ := hk.mul (C_bd g (a.wb g))
  have hr : (∫ z in J g l, a.rCost h (z,y)) ≤
      ∫ z in J g l, a.K₀ (z,y)*(last g (a.w g) z-row (lowerCut g) (σ l) a.O y)+
        a.K₀ (z,y)*(∫ ξ in band g, a.center (y,ξ)) - a.K₀ (z,y)*C g (a.w g) z := by
    refine setIntegral_mono_on_ae ((a.rb b.meas).comp (measurable_id.prodMk measurable_const)).int.integrableOn
      ((h₁.add h₂).sub h₃).int.integrableOn measurableSet_Ioo ?_
    filter_upwards [hp] with z hz _
    have hn : N h z y ≤ 1-q g+exc g z := hz (h₀.2.trans_le (σ l).2.2)
    dsimp only [rCost,id_eq,last]
    rw [← mul_add,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn,he]) (a.K_nonneg _)
  rw [integral_sub (h₁.add h₂).int.integrableOn h₃.int.integrableOn,
    integral_add h₁.int.integrableOn h₂.int.integrableOn,integral_mul_const] at hr
  unfold kPart
  linarith only [hr,a.cross_bill c b d h₀ (hy h₀)]

#print axioms k_part
end Colouring.Continuum.Strip.Marker
