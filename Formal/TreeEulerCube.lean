module

public import TreeEulerChannels
public import StrictEulerSlack

@[expose] public section


/-! R10. A band-cube contribution is paid by omissions from the B
interface over the low arm. No optimal replacement of that cube is used. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (c : Frame f g h l p n)

abbrev arm (g : Rule) (l : I) := Arms.H g l (β g l)
def tariff (g : Rule) (l : I) := 3*Large.gap g*(height g l+Large.gap g)/β g l
def omitB (g h : Rule) (v : Pair) := Large.gap g-outX g h v

lemma omitB_bd (g : Rule) (hh : Measurable h) : Bounded (omitB g h) :=
  (Bounded.const _).sub (outX_bd g hh)

lemma prev_bd (hh : Measurable h) {S : Set I} (hs : MeasurableSet S) :
    Bounded (prev h S) := by
  let A := {v:Pair × I | v.2∈S}
  have hw : prev h S = fun p:Pair => ∫ z:I, A.indicator
      (fun v => W h v.2 v.1.1 v.1.2) (p,z) := by
    funext p
    rw [prev,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z∈S
    · rw [indicator_of_mem hz,indicator_of_mem (show (p,z)∈A from hz)]
    rw [indicator_of_notMem hz,indicator_of_notMem (show (p,z)∉A from hz)]
  rw [hw]
  exact (((Collapse.bbits hh).comp (show Measurable (Prod.swap:Pair×I→T) from measurable_swap)).indicator
    (show MeasurableSet A from hs.preimage measurable_snd)).row

lemma prev_bounds (hh : Measurable h) {S : Set I} (hs : MeasurableSet S) (v : Pair) :
    prev h S v ∈ Icc (0:ℝ) (volume.real S) := by
  refine ⟨integral_nonneg (fun _ => (bits_bounds _ _).1),?_⟩
  have hi : Bounded (fun i => W h i v.1 v.2) :=
    (Collapse.bbits hh).comp (measurable_id.prodMk measurable_const)
  have he := setIntegral_mono_on hi.int.integrableOn (integrable_const 1) hs
    (fun _ _ => (bits_bounds _ _).2)
  rwa [setIntegral_const,smul_eq_mul,mul_one] at he

private lemma cell {P T A B c d b : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (ht : T ∈ Icc (0:ℝ) d) (hp : 0 ≤ P) (ha : A ∈ Icc (0:ℝ) b) (hab : A ≤ B) :
    3*c*P-3*T*B-4*T*P ≤ 3*c*P-3*c*T+(3*d*c/b)*(b-A) := by
  have hw : c-A ≤ c/b*(b-A) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right hcb ha.1]
  have hu := mul_le_mul ((sub_le_sub_left hab c).trans hw) ht.2 ht.1
    (mul_nonneg (div_nonneg hc hb.le) (sub_nonneg.mpr ha.2))
  have he : 3*d*c/b = 3*d*(c/b) := by ring
  rw [he]
  linarith only [hu,mul_nonneg ht.1 hp]

include a c
lemma arm_mass : volume.real (arm g l) = β g l :=
  Arms.H_mass (Arms.β_pos a c).le (Arms.β_cap g l)

theorem cube_allowance :
    (∫ v in Strip.band g ×ˢ Strip.band g, cube g h l v) ≤
      tariff g l*(∫ v in arm g l ×ˢ Strip.band g, omitB g h v) := by
  let G := Strip.band g
  let A := arm g l
  let r := height g l+Large.gap g
  have hh := c.blocks.meas
  have hm : MeasurableSet A := Arms.H_meas _ _ _
  have hn : MeasurableSet G := measurableSet_Ioo
  have hi := (inX_bd g hh).int.const_mul (3*r)
  have ho := (outX_bd g hh).int.const_mul (3*r)
  have hx := ((Bounded.const (X:=Pair) (β g l)).sub (prev_bd hh hm)).int.const_mul (tariff g l)
  have hp : (∫ v in G ×ˢ G, cube g h l v) ≤ ∫ v in G ×ˢ G,
      3*r*inX g h v - 3*r*outX g h v + tariff g l*(β g l-prev h A v) := by
    refine setIntegral_mono_on (cube_bd g l hh).int.integrableOn
      ((hi.sub ho).add hx).integrableOn (hn.prod hn) ?_
    intro v _
    have hb := prev_bounds hh hm v
    rw [show volume.real A=β g l from arm_mass a c] at hb
    refine cell (Arms.β_pos a c) (add_nonneg c.pos.le (sub_nonneg.mpr a.term.sel.orient))
      c.right.le (outX_bounds g hh a.term.sel v) (prev_bounds hh hn v).1 hb ?_
    have hw : Bounded (fun i => W h i v.1 v.2) :=
      (Collapse.bbits hh).comp (measurable_id.prodMk measurable_const)
    exact setIntegral_mono_set hw.int.integrableOn (Eventually.of_forall fun _ => (bits_bounds h _).1)
      (Eventually.of_forall fun _ h => h.1)
  have hs : (∫ v in G ×ˢ G, inX g h v) = ∫ v in G ×ˢ G, outX g h v := boxes hh hn hn hn
  have ht : (∫ v in G ×ˢ G, prev h A v) = ∫ v in A ×ˢ G, outX g h v := boxes hh hm hn hn
  erw [integral_add (hi.sub ho).integrableOn hx.integrableOn,
    integral_sub hi.integrableOn ho.integrableOn,integral_const_mul,integral_const_mul,hs,
    sub_self,zero_add,integral_const_mul,
    integral_sub (integrable_const _) (prev_bd hh hm).int.integrableOn,ht,
    setIntegral_const,smul_eq_mul,Tree.vprod] at hp
  unfold omitB
  rw [integral_sub (integrable_const _) (outX_bd g hh).int.integrableOn,
    setIntegral_const,smul_eq_mul,Tree.vprod,arm_mass a c]
  unfold A G at hp
  rw [band_mass a.term.sel] at hp ⊢
  unfold Large.gap at *
  linarith only [hp]

#print axioms cube_allowance
end Colouring.Continuum.Residual.Mark
