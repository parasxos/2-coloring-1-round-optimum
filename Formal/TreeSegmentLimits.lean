module

public import TreeSegmentEarly

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment
open Terminal ProjectionEstimates

variable {z:ℕ → I}
lemma half_limit (h : Segment f r δ Q) {i : I} (hi : (resume f) < i)
    (hg : ∀ᵐ y, i ≠ upperTrace (flipOuter f) y)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1)) :
    Converges (fun n => clone f (resume f) i (z n)) (half f (resume f) i) := by
  have mp : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae hg] with p hp
  rcases p with ⟨a,b,c⟩
  have hl := left_limit (flipOuter_alt h.alt) hz ht (x:=c) hp
  have hc := center_limit h.alt hz ht a i
  filter_upwards [ht.eventually (lt_mem_nhds h.m_lt),hl,hc] with n hn hu hv
  change f (z n,i,c) = _ at hu
  have h₀ := h.full_bit (h.X_lt.trans hn) (hz n) hi
  by_cases ha : (resume f) < a <;> by_cases hb : (resume f) < b <;> by_cases hd : (resume f) < c <;>
    simp only [clone,half,ha,hb,hd,ite_true,ite_false,ite_eq_left (And.intro hi hn),h₀,hu,hv]


variable (w:Stable f r)
include w

lemma closed_limit (h : Segment f r δ Q)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1))
    {x : I} (hx : (x:ℝ) ≠ upperCut f) :
    ∀ᶠ n in atTop, threshold f (x,z n) = 1 ↔ upperTrace f x = 1 := by
  rcases hx.lt_or_gt with hl|hl
  · have hh := upper_before_cut h.alt hl
    exact Eventually.of_forall fun n => iff_of_false
      ((threshold_le_upperTrace f x (hz n)).trans_lt hh).ne hh.ne
  obtain ⟨v,hv,he⟩ := plateau_after_cut h.alt (x:=x) ((h.left_closed w).symm.trans_lt hl)
  filter_upwards [ht.eventually (lt_mem_nhds hv)] with n hn
  exact iff_of_true (le_antisymm (threshold f _).2.2 (he.symm.trans_le
    (threshold_mono h.alt (show (x,v) ≤ (x,z n) from ⟨le_rfl,hn.le⟩))))
    (upper_after_cut h.alt hl)

private lemma limit_at (h : Segment f r δ Q)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1))
    {x b y : I} (hx : (x:ℝ) ≠ upperCut f) (hb : b ≠ (resume f)) (hb' : b < 1)
    (hr : b ≠ upperTrace f x) (hv : b ≠ upperTrace (flipOuter f) y)
    (hh : f (x,b,y) = if b < threshold f (x,y) then true else false) :
    ∀ᶠ n in atTop, half f (resume f) (z n) (x,b,y) = terminalRule f (resume f) (x,b,y) := by
  filter_upwards [ht.eventually (lt_mem_nhds h.m_lt),center_limit h.alt hz ht x y,
    left_limit h.alt hz ht hr,left_limit (flipOuter_alt h.alt) hz ht hv,
    closed_limit w h hz ht hx,test_limit hz ht (upperTrace (flipOuter f) y)]
    with n hn hc hl hu ha hd
  change f (z n,b,y) = _ at hu
  have ht' := h.full_bit (h.X_lt.trans hn) hb' hn
  rcases hb.lt_or_gt with h₀|h₀
  · by_cases l : (resume f) < x <;> by_cases r : (resume f) < y <;>
      simp only [terminalRule,extendAt,half,l,r,h₀.not_gt,ite_true,ite_false,clamped_low h₀,
        hl,hu,hh,ht',ite_eq_left hb']
  · by_cases l : (resume f) < x <;> by_cases r : (resume f) < y <;>
      simp only [terminalRule,extendAt,half,l,r,h₀,ite_true,ite_false,clamped_high h₀ hb',
        ha,hd,hc]

lemma second_limit (h : Segment f r δ Q) (hz : ∀ n, z n < 1)
    (ht : Tendsto z atTop (𝓝 1)) : Converges (fun n => half f (resume f) (z n)) (terminalRule f (resume f)) := by
  have px : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have pab : MeasurePreserving (fun p : T => (p.1,p.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_fst
  have pcb : MeasurePreserving (fun p : T => (p.2.2,p.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp measurePreserving_snd
  have pb := measurePreserving_snd.comp pab
  filter_upwards [px.quasiMeasurePreserving.ae (volume.ae_ne (⟨upperCut f,upperCut_box f⟩:I)),
    pb.quasiMeasurePreserving.ae ((volume.ae_ne (resume f)).and (volume.ae_ne (1:I))),
    pab.quasiMeasurePreserving.ae (graph_null (upperTrace_mono h.alt).measurable),
    pcb.quasiMeasurePreserving.ae (graph_null (upperTrace_mono (flipOuter_alt h.alt)).measurable),
    threshold_ae h.meas h.alt] with p hx hb hr hv hh
  exact limit_at w h hz ht (fun e => hx (Subtype.ext e)) hb.1
    (lt_of_le_of_ne p.2.1.2.2 hb.2) hr hv hh


#print axioms second_limit

end Segment
end Colouring.Continuum.WeightedLayer
