module

public import SharpMatchBlocks
public import StrictMatchInterval
public import LargeCut
public import LargeLimit

@[expose] public section


/-! K07. Extend the last slab to a lower cutoff. The guarded inputs
are fixed on every changed window. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
include a

variable (c:Fresh g h r l p)
lemma sel_sub (hd : cEdge g r ≤ d) (hr : d < w) : selected g d w ⊆ ringSet g d w := by
  have ht := a.pins.order.le.trans_lt (a.qedge.trans_le hd)
  rintro v (h|h)
  · exact ⟨⟨h.1,⟨ht.trans h.2.1.1,h.2.1.2⟩,h.2.2.1,h.2.2.2.trans hr⟩,fun e =>
      h.2.1.1.not_gt e.2.1.2⟩
  exact ⟨⟨⟨h.1.1.1.1,h.1.1.1.2.trans ((a.qedge.trans_le hd).trans hr)⟩,
    ⟨a.pins.order.le.trans_lt h.1.1.high,h.1.2⟩,ht.trans h.2.1,h.2.2⟩,
    fun e => h.2.1.not_gt e.2.2.2⟩

lemma trial_single (hd : cEdge g r ≤ d) (hr : d < w) (h : Rule) :
    piece g (trial g h d w) w \ piece g (trial g h d w) d =ᵐ[volume] selected g d w := by
  refine Eventually.of_forall fun v => ⟨fun h => ?_,fun hm => ?_⟩
  · have he : v∈ringSet g d w := ⟨h.1.2,fun e => h.2 ⟨h.1.1,e⟩⟩
    exact (trial_eq he).mp h.1.1
  have he := sel_sub a hd hr hm
  exact ⟨⟨(trial_eq he).mpr hm,he.1⟩,fun e => he.2 e.2⟩

include c
lemma trial_entry (hd : cEdge g r ≤ d) (w : I) :
    ∀ᵐ v : T, lowerCut (flipOuter g) < v.1 → gate g v.2.1 v.2.2 →
      trial g h d w v = true := by
  filter_upwards [entry a c] with v hv hx hy
  by_cases he : v ∈ ringSet g d w
  · by_contra hb
    rcases (trial_eq he).mp hb with hm|hm
    · exact hy.1.2.not_gt ((a.qedge.trans_le hd).trans hm.2.1.1)
    exact hy.1.2.not_gt hm.1.1.high
  simpa only [trial,ite_eq_right he] using hv hx hy

theorem trial_support (hd : cEdge g r ≤ d) (w : I) :
    ∀ᵐ v : T, trial g h d w v ≠ h v → v.1 ∈ Ioo (lowerCut g) w ∧
      v.2.1 ∈ Ioo (lowerCut (flipOuter g)) w ∧ v.2.2 ∈ Ioo (lowerCut (flipOuter g)) w ∧
      (v.2.1 < lowerCut g → v.2.2 < lowerCut g) := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have mz : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have my : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have hq := a.qedge.trans_le hd
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne d),c.idle,a.exterior,mz.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.pins.state.alt).measurable),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    my.quasiMeasurePreserving.ae (volume.ae_ne d),mz.quasiMeasurePreserving.ae (volume.ae_ne d),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae a.upper,a.high]
    with v hx' he hu hp hn hx hy hz hq' ho hf hv
  have hs : v ∈ ringSet g d w := by
    by_contra ht
    exact hv (by simp [trial,ht])
  obtain ⟨h₁,h₂,h₃⟩ := hs.1
  have hc : d<v.1 ∨ d<v.2.1 ∨ d<v.2.2 := by
    by_contra! h
    exact hs.2 ⟨⟨h₁.1,lt_of_le_of_ne h.1 hx'⟩,⟨h₂.1,lt_of_le_of_ne h.2.1 hy⟩,
      h₃.1,lt_of_le_of_ne h.2.2 hz⟩
  have test : (h v ≠ true ↔ v ∈ selected g d w) → False := by
    intro ht
    have hu := (trial_eq (h:=h) hs).trans ht.symm
    apply hv
    cases hj : trial g h d w v <;> cases hk : h v <;> simp [hj,hk] at hu ⊢
  have hxq : lowerCut g < v.1 := by
    rcases lt_or_gt_of_ne hx with hl|hl
    · exfalso
      apply test
      have ha' := hc.resolve_left (hl.trans hq).not_gt
      rcases lt_or_gt_of_ne hy with hj|hj
      · have hb := ha'.resolve_left hj.not_gt
        rw [he (.inl (fun h => hl.not_gt h.1)),ne_eq,hu hl (hd.trans_lt hb)]
        refine ⟨fun h => .inr ⟨⟨⟨⟨h₁.1,hl⟩,lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩,h₂.2⟩,
          hb,h₃.2⟩,?_⟩
        rintro (h|h)
        · exact (hj.not_gt h.2.1.1).elim
        exact h.1.1.2.not_gt
      have hpin : h v ≠ true := by
        rw [he (.inl (fun h => hl.not_gt h.1))]
        intro hh
        exact (a.bound hl).not_ge (le_trans ((hd.trans_lt hj).le.trans
          (threshold_of_bit a.pins.state.alt hh)) (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hp)))
      refine iff_of_true hpin ?_
      rcases lt_or_gt_of_ne hz with hk|hk
      · exact .inl ⟨h₁,⟨hj,h₂.2⟩,h₃.1,hk⟩
      exact .inr ⟨⟨⟨⟨h₁.1,hl⟩,(show upperTrace g v.1 ≤ cEdge g r from
        (a.bound hl).le).trans_lt (hd.trans_lt hj)⟩,h₂.2⟩,hk,h₃.2⟩
    exact hl
  refine ⟨⟨hxq,h₁.2⟩,h₂,h₃,fun hj => lt_of_le_of_ne (le_of_not_gt fun hk => ?_) hq'⟩
  apply test
  refine iff_of_false (fun h => h ?_) ?_
  · rw [he (.inl (fun h => hj.not_gt h.2.1))]
    rcases hc with h|h|h
    · exact hf (hd.trans_lt h) hj hk
    · exact ((hj.trans hq).not_gt h).elim
    exact ho (hd.trans_lt h) _ hj _ ((lowerCut g).2.1.trans_lt hxq)
  rintro (h|h)
  · exact (hj.trans hq).not_gt h.2.1.1
  exact hxq.not_gt h.1.1.1.2

omit a in
lemma fresh_same (hd:d≤σ l) : piece g h d =ᵐ[volume] piece g g d := by
  filter_upwards [c.idle] with v hv
  by_cases hm : v∈Large.cell g d
  · have hh : h v=g v := hv (.inl fun e =>
      e.2.2.elim (hm.1.2.trans_le hd).not_gt
        (fun hh => hh.elim (hm.2.1.2.trans_le hd).not_gt (hm.2.2.2.trans_le hd).not_gt))
    simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,hh]
  exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)

lemma unchanged (hd:d≤σ l) : accrued g h r d=accrued g g r d := by
  obtain ⟨hm,hj⟩:=stats_congr (fresh_same c hd)
  rw [accrued_eq c.meas,accrued_eq a.pins.state.meas,hm,hj]

lemma trial_unchanged (hd:d≤σ l) (w:I) : accrued g (trial g h d w) r d=accrued g g r d := by
  have he : piece g (trial g h d w) d =ᵐ[volume] piece g h d := by
    filter_upwards with v
    by_cases hm : v∈Large.cell g d
    · have ht : trial g h d w v=h v := by
        simp [trial,show v∉ringSet g d w from fun e => e.2 hm]
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,ht]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  obtain ⟨hm,hj⟩:=stats_congr (he.trans (fresh_same c hd))
  rw [accrued_eq (trial_meas a.pins.state.alt c.meas d w),accrued_eq a.pins.state.meas,hm,hj]

#print axioms trial_support
#print axioms trial_unchanged
end Colouring.Continuum.Residual.Arms.Step
