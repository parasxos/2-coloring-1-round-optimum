module

public import StrictStripeGain
public import SharpKernelInitial
public import DeleteCount

@[expose] public section


/-! A04. Ordered pair tests near the two cuts. The price at each
omitted incoming action is at least the square side. Above the side,
monotonicity gives the second lower bound, 1 minus the incoming degree. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian ZPlateau
variable {f : Rule} {s b y : I}

def Square (f : Rule) (s : I) := ∀ᵐ p : Pair, p.1<s → p.2<s → threshold f p = 0

lemma square_flip (h : Square f s) : Square (flipOuter f) s := by
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  filter_upwards [mp.quasiMeasurePreserving.ae h] with p hp hx hy
  exact hp hy hx

lemma square_cap (ha : Alternating f) (h : Square f s) :
    ∀ᵐ b, b<s → ∀ x : I, 0<x → N f x b ≤ 1-(s:ℝ) := by
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with b hb hs x hx
  have hz : {z | f (z,x,b) = true} ≤ᵐ[volume] Ici s := by
    filter_upwards [hb] with z hz ht
    exact le_of_not_gt fun h' => (threshold_pos ha hx ht).ne' (hz h' hs)
  have e := len_ae hz
  rwa [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2)] at e

lemma ordered_nonneg (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : Pair, 0 ≤ excess f p.1 p.2 := by
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.1 g hg.nullMeasurable
  filter_upwards [incoming_of_ordered hf ho] with p hp
  unfold IncomingTest at hp
  simp only [one_mul] at hp
  change base f p.1 ≤ N f p.1 p.2 + D f p.1 p.2 - N f p.1 p.2 * D f p.1 p.2 -
    charge (flipOuter f) p.2 p.1 - charge f p.1 p.2 at hp
  unfold excess K
  linarith only [hp]

lemma excess_le (hf : Measurable f) (ha : Alternating f)
    (hb : b<s) (hy : s≤y) (hn : ∀ x : I, 0<x → N f x b ≤ 1-(s:ℝ)) :
    let η := 1-N f b y
    excess f b y + charge f b y + max (η-s) 0 ^ 2 ≤ η*(D f b y-s) := by
  let η := 1-N f b y
  let j := max (η-s) 0
  let w := fun x => W f x b y
  let n := fun x => N f x b
  let c := (s:ℝ)+j
  have iw : Bounded w := (bbits hf).comp (v:=fun x => (x,b,y)) (by fun_prop)
  have in' : Bounded n := (N_bd hf).comp (v:=fun x => (x,b)) (by fun_prop)
  have he : (∫ x, c - c*w x - (Iio s).indicator (fun _ => j) x) ≤
      ∫ x, (1-n x)-w x+w x*n x := by
    apply integral_mono_ae (((integrable_const c).sub (iw.int.const_mul c)).sub
      ((integrable_const _).indicator measurableSet_Iio))
      ((((integrable_const 1).sub in'.int).sub iw.int).add (iw.mul in').int)
    filter_upwards [volume.ae_ne (0:I)] with x hx
    simp only [Pi.sub_apply,Pi.add_apply]
    have hu : n x ≤ 1-(s:ℝ) := hn _ (lt_of_le_of_ne x.2.1 hx.symm)
    have hw : w x = 0 ∨ w x = 1 := bitW _ _
    by_cases h : x ∈ Iio s
    · rw [indicator_of_mem h]
      unfold c
      rcases hw with e|e <;> rw [e] <;> linarith only [hu,show 0 ≤ j from le_max_right _ _]
    rw [indicator_of_notMem h]
    have hv : n x ≤ N f b y := measureReal_mono (μ:=volume)
      (show {z | f (z,x,b) = true} ⊆ {z | f (z,b,y) = true} from fun _ hz =>
        Bool.le_iff_imp.mp (ha le_rfl (hb.le.trans (le_of_not_gt h)) (hb.le.trans hy)) hz)
    have hc : c ≤ 1-n x := by
      unfold c j η
      rw [← le_sub_iff_add_le']
      exact max_le (by linarith only [hv]) (by linarith only [hu])
    rcases hw with e|e <;> rw [e] <;> linarith only [hc]
  erw [integral_sub ((integrable_const c).sub (iw.int.const_mul c))
    ((integrable_const _).indicator measurableSet_Iio),
    integral_sub (integrable_const c) (iw.int.const_mul c),integral_const_mul,
    integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,massIio,
    integral_add (((integrable_const 1).sub in'.int).sub iw.int) (iw.mul in').int,
    integral_sub ((integrable_const 1).sub in'.int) iw.int,integral_sub (integrable_const 1) in'.int,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at he
  have heq : (∫ x, w x) = N f b y := Collapse.int_in hf (b,y)
  have hq : (∫ x, w x*n x) = charge (flipOuter f) y b := rfl
  rw [heq,hq] at he
  have hx : j*(η-s) = j^2 := by
    unfold j
    rcases le_total 0 (η-s) with h|h
    · rw [max_eq_left h,sq]
    rw [max_eq_right h];ring
  unfold c n at he
  change excess f b y + charge _ _ _ + j^2 ≤ _
  unfold excess K base
  unfold η at hx
  linarith only [he,hx]

lemma pair_price (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hz : Square f s) :
    ∀ᵐ p : Pair, p.1<s → s≤p.2 → 0<D f p.1 p.2 →
    (s:ℝ) ≤ D f p.1 p.2 ∧ charge f p.1 p.2 ≤
      s*(D f p.1 p.2-s)+(D f p.1 p.2-s)^2/4 ∧
    charge f p.1 p.2 ≤ (1-N f p.1 p.2)*(D f p.1 p.2-s) := by
  filter_upwards [ordered_nonneg hf h,full_implies_zero hf h,
    measurePreserving_fst.quasiMeasurePreserving.ae (square_cap ha hz)] with p hp he hn
  intro l r hd
  let η := 1-N f p.1 p.2
  have hη : 0 < η := sub_pos.mpr (lt_of_le_of_ne (show N f p.1 p.2 ≤ 1 from measureReal_le_one)
    (fun e => hd.ne' (he.1 e)))
  let d := D f p.1 p.2-s
  let j := max (η-s) 0
  have k : excess f p.1 p.2 + charge f p.1 p.2+j^2 ≤ η*d := excess_le hf ha l r (hn l)
  have hg : 0 ≤ charge f p.1 p.2 := integral_nonneg fun z =>
    mul_nonneg (bits_bounds f _).1 (outDeg f _).2.1
  have hw : 0 ≤ d := nonneg_of_mul_nonneg_right
    ((add_nonneg (add_nonneg hp hg) (sq_nonneg _)).trans k) hη
  refine ⟨sub_nonneg.mp hw,?_,?_⟩
  · change charge f p.1 p.2 ≤ s*d+d^2/4
    linarith only [k,hp,sq_nonneg (2*j-d),
      mul_le_mul_of_nonneg_right (show η-s ≤ j from le_max_left _ _) hw]
  change charge f p.1 p.2 ≤ η*d
  linarith only [k,hp,sq_nonneg j]

#print axioms pair_price
end Colouring.Continuum.Stripe
