module

public import SharpEulerColumns
public import StrictEulerSlack

@[expose] public section


/-! R10. A positive residual trace charge is incompatible with the
incoming exterior action. At the top h ranks the bit is then forced. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


lemma defect_box (g:Rule) (l:I) (v:Pair) : defect g l v ∈ Icc (0:ℝ) 1 := ind_box _ _

include a
lemma defect_zero (hx:x∈Arms.H g l (height g l)) (hf:g (x,i,y)≠true) :
    defect g l (i,y) = 0 := by
  apply indicator_of_notMem
  intro hi
  change height g l ≤ ∫ z in Ioo (lowerCut g) (σ l),W g z i y at hi
  have hw : Integrable (fun z=>W g z i y) volume :=
    ((Collapse.bbits a.flat.meas).comp (measurable_id.prodMk measurable_const)).int
  have he : (∫ z in Ioo (lowerCut g) x,W g z i y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz =>
      W_false fun h => hf (Bool.le_iff_imp.mp (a.flat.alt hz.2.le le_rfl le_rfl) h))
  have hm := setIntegral_mono_on (s:=Ioo x (σ l)) hw.integrableOn (integrable_const 1)
    measurableSet_Ioo (fun _ _ => (bits_bounds g _).2)
  rw [setIntegral_const,smul_eq_mul,massIoo hx.1.2.le,mul_one] at hm
  rw [split_interval hw hx.1.1.le hx.1.2.le,he,zero_add] at hi
  linarith only [hi,hm,hx.2]

include c
lemma R_box (hx:x∈J g l) : R g l x ∈ Icc (0:ℝ) (cols g l-P₀ g l x) := by
  refine ⟨R_nn ..,le_sub_iff_add_le.mpr ?_⟩
  have hi : Integrable (fun i=>incomingTrace g l (x,i)) volume :=
    ((Strip.incoming_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)).int
  have h₀ : (∫ i in Arms.H g l (β g l),incomingTrace g l (x,i))=0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun i h => indicator_of_notMem ?_ _
    intro he
    have hu := in_support a.flat.alt hx.2 h.1 he
    exact (nA_strict a h).ne' (sub_eq_zero.mpr hu.2.symm)
  have he : P₀ g l x = ∫ i in J g l \ Arms.H g l (β g l),incomingTrace g l (x,i) := by
    rw [setIntegral_sdiff (H_meas ..) hi.integrableOn (H_J ..),h₀,sub_zero]
    rfl
  have hd : Integrable (fun i=>defect g l (x,i)) volume :=
    ((defect_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)).int
  rw [R,he,←integral_add hd.integrableOn hi.integrableOn]
  have hw : (∫ _ in J g l \ Arms.H g l (β g l),(1:ℝ))=cols g l := by
    rw [setIntegral_const,smul_eq_mul,measureReal_sdiff (H_J ..) (H_meas ..),
      H_mass (β_pos a c).le (β_cap g l),massIoo (child_gap a c.blocks).1.le,mul_one]
    exact sub_sub_cancel _ _
  refine le_trans ?_ hw.le
  refine setIntegral_mono_on (hd.add hi).integrableOn (integrable_const 1) (band_of_high ..) ?_
  intro i _
  by_cases hh : inDeg g (x,i)≤l
  · have hh' : incoming g g l (x,i)=0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun z hz => W_false
        (fun h => cut_high (x:=i) (y:=x) (flipOuter_alt a.flat.alt) hh hz.2 h))
    have hu : (x,i)∉{v:Pair|height g l≤ incoming g g l v} :=
      fun h => c.pos.not_ge (le_trans h hh'.le)
    rw [defect,indicator_of_notMem hu,zero_add]
    exact (ind_box _ _).2
  rw [incomingTrace,indicator_of_notMem (show (x,i)∉{v:Pair| inDeg g v≤l} from hh),add_zero]
  exact (defect_box ..).2

lemma w_cap (x:I) : w g l x ≤ β g l := by
  have hi : Integrable (fun i=>defect g l (i,x)) volume :=
    ((defect_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int
  have hm := setIntegral_mono_on (s:=Arms.H g l (β g l)) hi.integrableOn (integrable_const 1)
    (H_meas ..) (fun _ _ => (defect_box ..).2)
  rw [setIntegral_const,smul_eq_mul,H_mass (β_pos a c).le (β_cap g l),mul_one] at hm
  exact hm

#print axioms R_box
#print axioms defect_zero
end Colouring.Continuum.Residual.Mark
