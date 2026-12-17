module

public import SharpChildSquare
public import SharpStripLayer

@[expose] public section


/-! W10. Bound the price of an omitted exterior pair by the chord
on the interval of possible plateau row lengths. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Balance
open Colouring.Continuum.Action ZPlateau
open Collapse (n Bounded)
variable {f : Rule} {r w : I}

def tip (f : Rule) : I := ⟨plateauCut f,plateauCut_box f⟩
def bar (f : Rule) := 1-plateauCut (flipOuter f)
def slope (f : Rule) (r : I) := max (bar f-(q f-r)) 0
def cap (f : Rule) (r : I) := max (bar f) (q f-r)
def factor (f : Rule) (r w x : I) :=
  (Ioc w (tip f)).indicator (fun _ => slope f r) x +
    (Ioi (lowerCut f)).indicator (exc f) x
def bill (f : Rule) (r w : I) :=
  ((plateauCut f-w)*slope f r+(∫ x in Ioi (lowerCut f), exc f x))/cap f r

lemma factor_bd (f : Rule) (r w : I) : Bounded (factor f r w) :=
  ((Bounded.const _).indicator measurableSet_Ioc).add ((Strip.exc_bd f).indicator measurableSet_Ioi)

lemma factor_pos (f : Rule) (r w x : I) : 0 ≤ factor f r w x :=
  add_nonneg (indicator_nonneg (fun _ _ => le_max_right _ _) _)
    (indicator_nonneg (fun _ _ => measureReal_nonneg) _)

lemma cap_pos (h : r<lowerCut f) : 0 < cap f r :=
  (sub_pos.mpr (show (r:ℝ)<q f from h)).trans_le (le_max_right _ _)

lemma row_le (ha : Alternating f) {x:I} (hx : x<1) : row (hiC f) x ≤ bar f := by
  have hh : {y | (x,y)∈hiC f} ⊆ Ici (tip (flipOuter f)) := by
    intro y hy
    exact le_of_not_gt fun h => (plateau_before_cut (flipOuter_alt ha) h x hx).ne hy
  have he := measureReal_mono (μ:=volume) hh
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (tip (flipOuter f)).2.2)] at he
  exact he

lemma exc_cap (hr : r < lowerCut f) (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ w)
    {x:I} (hx : w<x) : exc f x ≤ q f-r := by
  have hh : {z | z<lowerCut f ∧ x<upperTrace f z} ≤ᵐ[volume] Ioo r (lowerCut f) := by
    filter_upwards [hl,volume.ae_ne r] with z hz hn h
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun h' => hx.not_ge (h.2.le.trans (hz h'))) hn.symm,h.1⟩
  exact (len_ae hh).trans_eq (massIoo hr.le)

lemma in_exc (hf : Measurable f) (ha : Alternating f) :
    ∀ᵐ p : Pair, n f p ≤ 1-q f+exc f p.1 := by
  have mx : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  have my : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
  filter_upwards [mx.quasiMeasurePreserving.ae (inverseD_ae ha),
    my.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hx hy
  have h : {z | (z,p) ∈ event f} ⊆ {z | (outDeg f (z,p.1):ℝ)=0}ᶜ :=
    fun z hz => out_positive_of_bit ha (lt_of_le_of_ne p.2.2.2 hy) hz
  have hm : MeasurableSet {z | (outDeg f (z,p.1):ℝ)=0} := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_id.prodMk (measurable_const (a:=p.1))))
    (measurable_const (a:=(0:ℝ)))
  have he := measureReal_mono (μ:=volume) h
  rw [measureReal_compl hm,probReal_univ] at he
  change n f p ≤ 1-inverseD f p.1 at he
  rw [show inverseD f p.1 = inverseTrace f p.1 from hx] at he
  exact he.trans (by linarith only [show q f ≤ inverseTrace f p.1+exc f p.1 from lower_exc f p.1])

theorem dividend (hf : Measurable f) (ha : Alternating f)
    (hr : r<lowerCut f) (hw : lowerCut f ≤ w)
    (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ w) :
    ∀ᵐ p : Pair, (missing f w).indicator (price f r) p * cap f r ≤
      factor f r w p.1 * row (hiC f) p.2 := by
  have my : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
  filter_upwards [in_exc hf ha,my.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hp hy
  have hh : 0 ≤ row (hiC f) p.2 := measureReal_nonneg
  by_cases h : p∈missing f w
  · have hy' : p.2<1 := lt_of_le_of_ne p.2.2.2 hy
    have hx : w < p.1 := h.1.1
    have hu : p.1 ≤ tip f := by
      by_contra! h'
      have h₀ : (outDeg f p:ℝ) = 0 := not_not.mp h.2
      have ha' := le_of_outDeg_zero ha h₀
      rw [upper_after_cut ha ((upper_le_plateau f).trans_lt h')] at ha'
      exact hy'.not_ge ha'
    rw [indicator_of_mem h,factor,indicator_of_mem (show p.1∈Ioc w (tip f) from ⟨hx,hu⟩),
      indicator_of_mem (show p.1∈Ioi (lowerCut f) from hw.trans_lt hx)]
    have hc := (row_le ha hy').trans (show bar f ≤ cap f r from le_max_left _ _)
    have hm : slope f r = cap f r-(q f-r) := by
      unfold slope cap; rcases le_total (bar f) (q f-r) with h|h
      · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
      rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    rw [hm,price]
    linarith only [mul_le_mul_of_nonneg_right hp (cap_pos hr).le,
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (exc_cap hr hl hx))]
  rw [indicator_of_notMem h,zero_mul]
  exact mul_nonneg (factor_pos ..) hh

#print axioms dividend
end Colouring.Continuum.WeightedLayer.Balance
