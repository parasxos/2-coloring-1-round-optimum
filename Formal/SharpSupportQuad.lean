module

public import SharpSupportSlots

@[expose] public section


/-! W03. The exact quadratic coefficient for any bounded centered
direction at an optimal parent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}


lemma pair_change (hh:Measurable h) (hb:Bounded b) (he:(∫x,b x)=0) (v:Pair) :
    (∫ p:Pair,weights b (b v.1+b v.2) (b v.1*b v.2) p*
        ((1-W h p.1 v.1 v.2)*W h v.1 v.2 p.2-value h)) =
    b v.1*b v.2*(1-N h v.1 v.2)*D h v.1 v.2+
    (b v.1+b v.2)*nB h b v*D h v.1 v.2-
    (b v.1+b v.2)*(1-N h v.1 v.2)*dB h b v-
    nB h b v*dB h b v - b v.1*b v.2*value h := by
  have hf : Bounded (fun x => W h x v.1 v.2) :=
    (bbits hh).comp (measurable_id.prodMk measurable_const)
  have hg : Bounded (fun x => W h v.1 v.2 x) :=
    (bbits hh).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hd : (∫ y,b y*W h v.1 v.2 y) = -dB h b v := by
    unfold dB
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hb.int (hb.mul hg).int,he,zero_sub,neg_neg]
  have hi : (∫ x,W h x v.1 v.2)=N h v.1 v.2 := Collapse.int_in hh v
  have ho : (∫ x,W h v.1 v.2 x)=D h v.1 v.2 := Collapse.int_out hh v
  rw [exterior_pair hb he ((Bounded.const 1).sub hf) hg,hd,
    integral_sub (integrable_const _) hf.int,hi,ho,integral_const,probReal_univ,one_smul]
  unfold nB
  ring

set_option maxHeartbeats 600000 in
theorem quad (hh:Measurable h) (ho:Tree.Best 1 (event h))
    (hb:Bounded b) (he:(∫x,b x)=0) :
    (∫ v:Pair,b v.1*b v.2*(1-N h v.1 v.2)*D h v.1 v.2)+
    (∫ v:Pair,(b v.1+b v.2)*nB h b v*D h v.1 v.2)-
    (∫ v:Pair,(b v.1+b v.2)*(1-N h v.1 v.2)*dB h b v)-
    (∫ v:Pair,nB h b v*dB h b v) ≤ 0 := by
  have ha := ho.quadratic_nonpos (event_meas hh) (show Tree.Direction b from ⟨hb.meas,hb.bound⟩)
  rw [quadratic_slots hh hb] at ha
  have hu : Bounded (fun v:Pair => b v.1*b v.2) :=
    (hb.comp measurable_fst).mul (hb.comp measurable_snd)
  have hv : Bounded (fun v:Pair => b v.1+b v.2) :=
    (hb.comp measurable_fst).add (hb.comp measurable_snd)
  have hn := (Bounded.const 1).sub (N_bd hh)
  have h₁ := ((hu.mul hn).mul (D_bd hh)).int
  have h₂ := ((hv.mul (nB_bd hh hb)).mul (D_bd hh)).int
  have h₃ := ((hv.mul hn).mul (dB_bd hh hb)).int
  have h₄ := ((nB_bd hh hb).mul (dB_bd hh hb)).int
  have h₅ := hu.int.mul_const (value h)
  have hz : (∫ v:Pair,b v.1*b v.2*value h) = 0 := by
    rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul,he,zero_mul,zero_mul]
  simp_rw [pair_change hh hb he] at ha
  erw [integral_sub (((h₁.add h₂).sub h₃).sub h₄) h₅,
    integral_sub ((h₁.add h₂).sub h₃) h₄,integral_sub (h₁.add h₂) h₃,integral_add h₁ h₂,hz,sub_zero] at ha
  exact ha

#print axioms quad
end Colouring.Continuum.Residual.Arms
