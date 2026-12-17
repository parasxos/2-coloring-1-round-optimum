module

public import StrictTerminalRoute
public import TreeProjectionData
public import SharpProjectionTail

@[expose] public section


/-! P09. The saturated low rectangle gives a fixed response on the
third position when the middle rank lies below X. Two terminal outer
positions force one. The long-distance coupling needs only one of
the two bits to be constant, decided by the shared outgoing degree. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ProjectionEstimates
open ZPlateau
variable {f : Rule} {e X m : I}

lemma X_lt (h : ProjectionEstimates f e X m) : X < m :=
  show (X:ℝ) < m by linarith only [h.Xhigh,h.low]

lemma full_cell (h : ProjectionEstimates f e X m) {a c : I}
    (ha : X < a) (hc : m < c) : threshold f (a,c) = 1 := by
  have he : volume (Ioo X a ×ˢ Ioo m c) ≠ 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,unitInterval.volume_Ioo,unitInterval.volume_Ioo]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne'
  obtain ⟨p,hp,he'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he
    (ae_restrict_of_ae h.rectangle)
  exact le_antisymm (threshold f _).2.2
    ((he' hp.1.1 (h.above.trans_lt hp.2.1)).symm.trans_le
      (threshold_mono h.sel.alt (show p ≤ (a,c) from ⟨hp.1.2.le,hp.2.2.le⟩)))

lemma full_bit (h : ProjectionEstimates f e X m) {a b c : I}
    (ha : X < a) (hb : b < 1) (hc : m < c) : f (a,b,c) = true :=
  bit_of_lt h.sel.alt (hb.trans_eq (h.full_cell ha hc).symm)

lemma saturated (h : ProjectionEstimates f e X m) :
    ∀ᵐ a, a < e → ∀ i, m < i → i < 1 → threshold f (a,i) = upperTrace f a := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae
    (h.zeros.and (zero_saturates h.sel.meas h.sel.alt h.sel.min))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with a ha
  intro l i hi hi'
  obtain ⟨x,hx,hx',hz,hy⟩ := regular_between (σ i).2.1
    (show (σ i:ℝ) < σ m from unitInterval.symm_lt_symm.mpr hi) (σ m).2.2 ha
  have hxi : σ x ≤ i := by
    rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]
    exact le_of_lt hx
  exact le_antisymm (threshold_le_upperTrace _ _ hi')
    ((hy (hz hx' l)).symm.trans_le (threshold_mono h.sel.alt
      (show (a,σ x) ≤ (a,i) from ⟨le_rfl,hxi⟩)))

def lowPair (f : Rule) (X m a b : I) := b < X →
  ∀ i j, m < i → i < 1 → m < j → j < 1 → f (a,b,i) = f (a,b,j)

lemma low_pair (h : ProjectionEstimates f e X m) :
    ∀ᵐ p : I × I, lowPair f X m p.1 p.2 := by
  have ne : ∀ᵐ p : I × I, p.2 ≠ upperTrace f p.1 := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae (p:=fun p : I × I => p.2 ≠ upperTrace f p.1)
      (measurableSet_eq_fun measurable_snd ((upperTrace_mono h.sel.alt).measurable.comp
        measurable_fst)).compl]
    exact Eventually.of_forall fun x => volume.ae_ne (upperTrace f x)
  filter_upwards [ne,measurePreserving_fst.quasiMeasurePreserving.ae h.saturated] with p hn hs
  intro hb i j hi hi' hj hj'
  by_cases ha : p.1 < e
  · have eq (z : I) (hz : m < z) (hz' : z < 1) :
        f (p.1,p.2,z) = true ↔ p.2 < upperTrace f p.1 := by
      rw [← hs ha z hz hz']
      exact ⟨fun he => lt_of_le_of_ne (threshold_of_bit h.sel.alt he)
        (fun h' => hn (h'.trans (hs ha z hz hz'))),bit_of_lt h.sel.alt⟩
    exact Bool.eq_iff_iff.mpr ((eq _ hi hi').trans (eq _ hj hj').symm)
  obtain ⟨x,hx,hx'⟩ := h.proj.x_lower _ hb
  obtain ⟨y,hy,hy',hy''⟩ := regular_between x.2.1 (show (x:ℝ)<e from hx) e.2.2 h.saturated
  have he : y ≤ p.1 := le_trans (le_of_lt (show y < e from hy')) (le_of_not_gt ha)
  have hl : p.2 < upperTrace f y := hx'.trans_le (upperTrace_mono h.sel.alt (le_of_lt hy))
  have eq (z : I) (hz : m < z) (hz' : z < 1) : f (p.1,p.2,z) = true :=
    bit_of_lt h.sel.alt ((hl.trans_eq (hy'' hy' z hz hz').symm).trans_le
      (threshold_mono h.sel.alt (show (y,z) ≤ (p.1,z) from ⟨he,le_rfl⟩)))
  exact (eq _ hi hi').trans (eq _ hj hj').symm

lemma high_incoming (h : ProjectionEstimates f e X m) {x b : I} (hx : m < x) (hb : b < 1) :
    (inDeg f (x,b):ℝ) ≤ 1 - t f := by
  have he : {y | f (y,x,b) = true} ⊆ Ici (lowerCut f) := by
    intro y hy
    change lowerCut f ≤ y
    refine le_of_not_gt (fun hl => ?_)
    have hw : (x:ℝ) ≤ upperTrace f y :=
      (threshold_of_bit h.sel.alt (show f (y,x,b) = true from hy)).trans
        (threshold_le_upperTrace f y hb)
    linarith only [hw,h.proj.caps.1 _ hl,h.low,show (m:ℝ) < x from hx]
  have hi := measureReal_mono (μ:=volume) he
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut f).2.2)] at hi
  exact hi.trans (sub_le_sub_left h.proj.less.le _)

def farPair (f : Rule) (m b c : I) := (outDeg f (b,c):ℝ) < 1-(m:ℝ) →
  ∀ i, m < i → f (i,b,c) = true

lemma far_pair (h : ProjectionEstimates f e X m) :
    ∀ᵐ p : I × I, farPair f m p.1 p.2 := by
  filter_upwards [prior_response h.sel.min h.sel.meas,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hp hn
  intro hD i hi
  obtain ⟨x,hx,hx',he⟩ := regular_between m.2.1 (show (m:ℝ) < i from hi) i.2.2 hp
  apply Bool.le_iff_imp.mp (h.sel.alt (show x ≤ i from le_of_lt hx') le_rfl le_rfl)
  apply he.mpr
  linarith only [h.high_incoming (x:=x) hx (lt_of_le_of_ne p.1.2.2 hn),hD,h.low]

lemma far_bit (h : ProjectionEstimates f e X m) {b c i : I}
    (hd : ¬(outDeg f (b,c):ℝ) < 1-(m:ℝ)) (hi : m < i) : f (b,c,i) = true := by
  by_contra hn
  have he : (outDeg f (b,c):ℝ) ≤ 1-(i:ℝ) :=
    value_upper (flipOuter_alt h.sel.alt) (i:=c) (x:=b) (z:=i) hn
  exact hd (he.trans_lt (sub_lt_sub_left (show (m:ℝ) < i from hi) 1))

#print axioms low_pair
#print axioms far_pair
end Colouring.Continuum.ProjectionEstimates
