module

public import SharpStripFactor

@[expose] public section


/-! A07. Retention of the old cutoff allowance, with both upper
bounds obtained from exactly the same measured K contribution. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Shell
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y z : I} {p : Blocks} {w₀ w₁ : I → ℝ}
  (d : Shell f g l w₀ w₁) (a : Endpoint f g e X s m) (b : Prefix f g h l p)
  (hr : Frame (t g-l) (u g) (q g-t g) (rm f) (vm f))

include d a b hr

private lemma per_entry (hy : y ∈ J g l) (hz : z ∈ J g l) :
    kVal g l (w₀+w₁) y z ≤ slope (L g l) (u g) (cols g l)*M g l y+
      baseExcess g w₀ z*(M g l y/(t g-l))+
      paidExcess g w₀ w₁ z*min 1 (M g l y/(t g-l)) := by
  have ht := last_cap a b hr d.both (d.range_sum.mono fun _ h hl => (h hl).2) hz
  have hu : last g (w₀+w₁) z ≤ u g+baseExcess g w₀ z+paidExcess g w₀ w₁ z := by
    have hh := base_upper a d.base z
    unfold last at hh ⊢
    unfold paidExcess
    linarith only [hh]
  have hc : row (lowerCut g) (σ l) (centralTrace g l) y ≤ L g l :=
    row_cap a.flat.meas (child_gap a b).1.le _
  unfold M
  rw [L_eq] at ht hc ⊢
  exact ext_price hr.ap (row_floor a.flat.meas a.flat.alt hy) hc (ind_box _ _) ht hu (d.bp z) (d.pp z)

private lemma base_bill :
    (∫ z in F g l, baseExcess g w₀ z) ≤ (t g-l)*(rm f+vm f) := by
  have hc : (∫ z in F g l, baseExcess g w₀ z) ≤ ∫ z in J g l, baseExcess g w₀ z :=
    setIntegral_mono_set d.b_bd.int.integrableOn (Eventually.of_forall d.bp)
      (Eventually.of_forall fun _ h => h.1)
  linarith only [hc,d.base_total a b,mul_le_mul_of_nonneg_right hr.ad.le hr.vp]

private lemma column_gain (hy : y ∈ J g l) :
    (∫ z in J g l, kVal g l (w₀+w₁) y z) ≤
      (rows g l*slope (L g l) (u g) (cols g l)+(rm f+vm f))*M g l y+
      (∫ z in F g l, paidExcess g w₀ w₁ z)*min 1 (M g l y/(t g-l)) := by
  let m := M g l y
  let r := m/(t g-l)
  let c := slope (L g l) (u g) (cols g l)*m
  have hi := (kVal_bd a.flat.meas d.both l).comp
    (measurable_const (a:=y) |>.prodMk (measurable_id (α:=I)))
  have hh : (∫ z in F g l, kVal g l (w₀+w₁) y z) ≤
      ∫ z in F g l, c+baseExcess g w₀ z*r+paidExcess g w₀ w₁ z*min 1 r := by
    refine setIntegral_mono_on hi.int.integrableOn
      (((Bounded.const c).add (d.b_bd.mul (Bounded.const r))).add
        (d.p_bd.mul (Bounded.const _))).int.integrableOn
      (fullRows_meas (central_bd a.flat.meas l) _ _) ?_
    exact fun _ hz => d.per_entry a b hr hy hz.1
  rw [integral_add ((Bounded.const c).add (d.b_bd.mul (Bounded.const r))).int.integrableOn
    (d.p_bd.int.mul_const _).integrableOn,integral_add (integrable_const _) (d.b_bd.int.mul_const _).integrableOn,
    setIntegral_const,smul_eq_mul,integral_mul_const,integral_mul_const] at hh
  have hp := M_pos a.flat.meas (child_gap a b).1.le y
  have hb : (∫ z in F g l, baseExcess g w₀ z)*r ≤ (rm f+vm f)*M g l y := by
    unfold r m
    rw [← mul_div_assoc,div_le_iff₀ hr.ap]
    linarith only [mul_le_mul_of_nonneg_right (d.base_bill a b hr) hp]
  rw [k_slice a.flat.meas a.flat.alt hy]
  refine hh.trans ?_
  rw [add_mul _ (rm f+vm f),mul_assoc]
  exact add_le_add_left (add_le_add_right hb _) _

theorem retention {R : I → ℝ} {w : ℝ} (hb : Bounded R)
    (hh : ∀ y, y∈J g l → min 1 (M g l y/(t g-l)) ≤ R y)
    (hc : (∫ z in F g l, paidExcess g w₀ w₁ z) ≤ w) :
    KGain g l (w₀+w₁) ≤ (rows g l*slope (L g l) (u g) (cols g l)+(rm f+vm f))*dM g l+
      w*(∫ y in J g l, R y) := by
  let c := rows g l*slope (L g l) (u g) (cols g l)+(rm f+vm f)
  have he : Bounded (fun y => ∫ z in J g l, kVal g l (w₀+w₁) y z) :=
    row_bd (kVal_bd a.flat.meas d.both l) _ _
  have hx : (∫ y in J g l, ∫ z in J g l, kVal g l (w₀+w₁) y z) ≤
      ∫ y in J g l, c*M g l y+w*R y := by
    refine setIntegral_mono_on he.int.integrableOn
      (((Bounded.const _).mul (M_bd a.flat.meas l)).add ((Bounded.const _).mul hb)).int.integrableOn
      measurableSet_Ioo ?_
    intro y hy
    refine (d.column_gain a b hr hy).trans (add_le_add_right ?_ _)
    have hp : 0 ≤ ∫ z in F g l, paidExcess g w₀ w₁ z := integral_nonneg d.pp
    exact mul_le_mul hc (hh _ hy) (le_min zero_le_one
      (div_nonneg (M_pos a.flat.meas (child_gap a b).1.le _) hr.ap.le)) (hp.trans hc)
  rw [integral_add ((M_bd a.flat.meas l).int.const_mul _).integrableOn (hb.int.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul] at hx
  exact hx

#print axioms retention
end Colouring.Continuum.Strip.Shell
