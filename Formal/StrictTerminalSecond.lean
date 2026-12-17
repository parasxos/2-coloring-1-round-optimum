module

public import StrictTerminalRule

@[expose] public section


/-! P09. Second ordered limit. Almost everywhere, approaching a
proper trace differs from a full trace. The closed projection on the
left makes full traces correspond to complete high columns there. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Terminal
variable {f : Rule} {e X m : I} {z : ℕ → I}

lemma clamped_low {b : I} (hb : b < m) (a : I) : b < clampAt m a ↔ b < a := by
  by_cases h : a = 1
  · simp [clampAt,h]
  simp [clampAt,h,lt_min_iff,hb]

lemma clamped_high {b : I} (hb : m < b) (hb' : b < 1) (a : I) :
    b < clampAt m a ↔ a = 1 := by
  by_cases h : a = 1
  · simp [clampAt,h,hb']
  simp [clampAt,h,lt_min_iff,hb.not_gt]

lemma test_limit (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1)) (a : I) :
    ∀ᶠ n in atTop, z n < a ↔ a = 1 := by
  by_cases h : a = 1
  · exact Eventually.of_forall fun n => iff_of_true ((hz n).trans_eq h.symm) h
  filter_upwards [ht.eventually (lt_mem_nhds (lt_of_le_of_ne a.2.2 h))] with n hn
  exact iff_of_false hn.not_gt h

lemma closed_limit (h : ProjectionEstimates f e X m)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1))
    {x : I} (hx : (x:ℝ) ≠ upperCut f) :
    ∀ᶠ n in atTop, threshold f (x,z n) = 1 ↔ upperTrace f x = 1 := by
  rcases hx.lt_or_gt with hl|hl
  · have hh := upper_before_cut h.sel.alt hl
    exact Eventually.of_forall fun n => iff_of_false
      ((threshold_le_upperTrace f x (hz n)).trans_lt hh).ne hh.ne
  obtain ⟨v,hv,he⟩ := plateau_after_cut h.sel.alt (x:=x) (h.proj.closed.1.symm.trans_lt hl)
  filter_upwards [ht.eventually (lt_mem_nhds hv)] with n hn
  exact iff_of_true (le_antisymm (threshold f _).2.2 (he.symm.trans_le
    (threshold_mono h.sel.alt (show (x,v) ≤ (x,z n) from ⟨le_rfl,hn.le⟩))))
    (upper_after_cut h.sel.alt hl)

private lemma limit_at (h : ProjectionEstimates f e X m)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1))
    {x b y : I} (hx : (x:ℝ) ≠ upperCut f) (hb : b ≠ m) (hb' : b < 1)
    (hr : b ≠ upperTrace f x) (hv : b ≠ upperTrace (flipOuter f) y)
    (hh : f (x,b,y) = if b < threshold f (x,y) then true else false) :
    ∀ᶠ n in atTop, half f m (z n) (x,b,y) = terminalRule f m (x,b,y) := by
  filter_upwards [ht.eventually (lt_mem_nhds h.high),center_limit h.sel.alt hz ht x y,
    left_limit h.sel.alt hz ht hr,left_limit (flipOuter_alt h.sel.alt) hz ht hv,
    closed_limit h hz ht hx,test_limit hz ht (upperTrace (flipOuter f) y)]
    with n hn hc hl hu ha hd
  change f (z n,b,y) = _ at hu
  have ht' := h.full_bit (h.X_lt.trans hn) hb' hn
  rcases hb.lt_or_gt with h₀|h₀
  · by_cases l : m < x <;> by_cases r : m < y <;>
      simp only [terminalRule,extendAt,half,l,r,h₀.not_gt,ite_true,ite_false,clamped_low h₀,
        hl,hu,hh,ht',ite_eq_left hb']
  · by_cases l : m < x <;> by_cases r : m < y <;>
      simp only [terminalRule,extendAt,half,l,r,h₀,ite_true,ite_false,clamped_high h₀ hb',
        ha,hd,hc]

lemma second_limit (h : ProjectionEstimates f e X m) (hz : ∀ n, z n < 1)
    (ht : Tendsto z atTop (𝓝 1)) : Converges (fun n => half f m (z n)) (terminalRule f m) := by
  have px : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have pab : MeasurePreserving (fun p : T => (p.1,p.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_fst
  have pcb : MeasurePreserving (fun p : T => (p.2.2,p.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp measurePreserving_snd
  have pb := measurePreserving_snd.comp pab
  filter_upwards [px.quasiMeasurePreserving.ae (volume.ae_ne (⟨upperCut f,upperCut_box f⟩:I)),
    pb.quasiMeasurePreserving.ae ((volume.ae_ne m).and (volume.ae_ne (1:I))),
    pab.quasiMeasurePreserving.ae (graph_null (upperTrace_mono h.sel.alt).measurable),
    pcb.quasiMeasurePreserving.ae (graph_null (upperTrace_mono (flipOuter_alt h.sel.alt)).measurable),
    threshold_ae h.sel.meas h.sel.alt] with p hx hb hr hv hh
  exact limit_at h hz ht (fun e => hx (Subtype.ext e)) hb.1
    (lt_of_le_of_ne p.2.1.2.2 hb.2) hr hv hh

theorem terminal_min (h : ProjectionEstimates f e X m) : point (terminalRule f m) = point f := by
  obtain ⟨z,hz,ht,h₀⟩ := Action.sample_high (half_min h)
  exact point_lim (fun _ => half_meas h.sel.meas h.sel.alt _ _)
    (terminal_meas h.sel.meas h.sel.alt _) (second_limit h hz ht)
    ((ht.eventually (lt_mem_nhds h.high)).mono h₀)

#print axioms terminal_min
end Colouring.Continuum.Terminal
