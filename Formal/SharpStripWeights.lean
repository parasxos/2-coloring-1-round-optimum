module

public import SharpStripIncoming

@[expose] public section


/-! A07. Separate the remaining K excess into an uncharged tail, the
bounded low omissions, and the term paid for by extending the prefix. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l z : I} {p : Blocks} {w₀ w₁ w : I → ℝ}

def lowExcess (g : Rule) (z : I) := max (exc g z-(q g-t g)) 0
def baseExcess (g : Rule) (w : I → ℝ) (z : I) := lowExcess g z+(C g w z-Z g z)
def paidExcess (g : Rule) (w₀ w₁ : I → ℝ) (z : I) := C g (w₀+w₁) z-C g w₀ z

lemma low_bd (g : Rule) : Bounded (lowExcess g) := by
  have ha : Antitone (lowExcess g) := by
    intro x y he
    exact max_le_max (sub_le_sub (measureReal_mono (μ:=volume)
      (show {z | z<lowerCut g ∧ y<upperTrace g z} ⊆ {z | z<lowerCut g ∧ x<upperTrace g z}
        from fun _ hz => ⟨hz.1,he.trans_lt hz.2⟩)) le_rfl) le_rfl
  refine ⟨ha.measurable,2,fun z => ?_⟩
  rw [lowExcess,abs_of_nonneg (le_max_right _ _)]
  have hh : exc g z ≤ 1 := measureReal_le_one
  have hq : 0 ≤ q g := (lowerCut g).2.1
  have ht : t g ≤ 1 := (lowerCut (flipOuter g)).2.2
  exact max_le (by linarith) (by norm_num)

lemma width_id (g : Rule) : 1-2*q g+(q g-t g)=u g := by unfold u;ring

lemma window_g (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hB : 0 < area (flipOuter f)) (hl : (l:ℝ) < 0.303*t f) :
    Frame (t g-l) (u g) (q g-t g) (rm f) (vm f) := by
  have hu : u g=u f := by rw [u,u,a.q_eq,a.t_eq]
  rw [hu,a.t_eq,a.q_eq]
  exact window a b hB hl

lemma low_total (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    (∫ z in J g l, lowExcess g z) ≤ (t g-l)*rm f := by
  let c : I := ⟨q g+rm f,add_nonneg (qpos a.term.sel).le (rm_nonneg a.active.sel),
    by linarith only [a.trim.2.1,a.q_eq,(lt_min_iff.mp a.left_limits).1,vm_nonneg a.active.sel]⟩
  let S := Ioc (lowerCut g) c
  have hp : (l:ℝ) ≤ t g := b.flat.trans a.firstLow_term.leR
  have hm : volume.real S=rm f := by
    rw [measureReal_def,unitInterval.volume_Ioc]
    change (ENNReal.ofReal (q g+rm f-q g)).toReal=rm f
    rw [add_sub_cancel_left,ENNReal.toReal_ofReal (rm_nonneg a.active.sel)]
  have he : (∫ z in J g l, lowExcess g z) ≤ ∫ z in J g l, S.indicator (fun _ => t g-l) z := by
    apply setIntegral_mono_on (low_bd g).int.integrableOn
      ((integrable_const _).indicator measurableSet_Ioc).integrableOn measurableSet_Ioo
    intro z hz
    rcases le_or_gt z c with h|h
    · rw [indicator_of_mem (show z∈S from ⟨hz.1,h⟩)]
      exact max_le (by linarith only [exc_le a.firstLow_term b.flat hz.1]) (sub_nonneg.mpr hp)
    rw [indicator_of_notMem (show z∉S from fun he => h.not_ge he.2)]
    exact max_le (sub_nonpos.mpr (price_small a h)) le_rfl
  refine he.trans ?_
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_comm]
  rw [measureReal_def,Measure.restrict_apply measurableSet_Ioc,← measureReal_def]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono (inter_subset_left :
    S ∩ J g l ⊆ S)).trans_eq hm) (sub_nonneg.mpr hp)

lemma last_cap (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hr : Frame (t g-l) (u g) (q g-t g) (rm f) (vm f))
    (hw : Bounded w) (hh : ∀ᵐ ξ, ξ ∈ band g → w ξ ≤ q g-t g) (hz : z∈J g l) :
    last g w z ≤ L g l := by
  unfold last
  rw [L_eq]
  rcases le_or_gt (z:ℝ) (1-q g) with h|h
  · rw [C_zero g hh (by linarith only [h] : (z:ℝ) ≤ 1-(t g+(q g-t g)))]
    linarith only [width_id g,exc_le a.firstLow_term b.flat hz.1]
  have hs : q g+rm f<(z:ℝ) := by linarith only [hr.rho,h,width_id g]
  linarith only [hr.ad,width_id g,price_small a hs,(C_box a.term.sel hw z).2]

lemma base_upper (a : Endpoint f g e X s m) (_hw : Bounded w) (z : I) :
    last g w z ≤ u g+baseExcess g w z := by
  unfold last baseExcess lowExcess
  rcases le_total z (edge g) with h|h
  · rw [Z_zero _ h]
    linarith only [width_id g,le_max_left (exc g z-(q g-t g)) 0]
  rw [exc_off a.flat h,Z]
  linarith only [width_id g,le_max_right (0-(q g-t g)) 0,(C_box a.term.sel zero_bd z).2]

end Colouring.Continuum.Strip
