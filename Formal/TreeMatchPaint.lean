module

public import TreeMatchForm

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

/-! K07. A competing strip partition changes only triples with both
leading ranks high, and only inside the comparison interval. -/
namespace Partition

def zone (g:Rule) (d w:I) := {v:T|
  v.1∈Ioo (lowerCut g) w ∧ v.2.1∈Ioo (lowerCut g) w ∧ v.2.2∈Large.region g w ∧
  (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2)}
def paint (g h:Rule) (d w:I) : Rule :=
  fun v=>if v∈zone g d w then !(decide (d<v.2.1 ∧ v.2.2<d)) else h v

lemma paint_meas (hh:Measurable h) (g:Rule) (d w:I) : Measurable (paint g h d w) := by
  have hm:MeasurableSet (zone g d w) := by
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd.fst).inter
      ((measurableSet_Ioo.preimage measurable_snd.snd).inter
      ((measurableSet_Ioi.preimage measurable_fst).union
      ((measurableSet_Ioi.preimage measurable_snd.fst).union
      (measurableSet_Ioi.preimage measurable_snd.snd)))))
  have hd : MeasurableSet {v:T|d<v.2.1 ∧ v.2.2<d} :=
    (measurableSet_Ioi.preimage measurable_snd.fst).inter
      (measurableSet_Iio.preimage measurable_snd.snd)
  apply Measurable.ite hm _ hh
  have he : (fun v:T => !(decide (d<v.2.1 ∧ v.2.2<d))) =
      fun v=>if v∈{u:T|d<u.2.1 ∧ u.2.2<d} then false else true := by
    funext v
    by_cases h:d<v.2.1 ∧ v.2.2<d <;>simp [h]
  rw [he]
  exact Measurable.ite hd measurable_const measurable_const

lemma support (ho:lowerCut (flipOuter g)≤lowerCut g) (d w:I) (h:Rule) :
    changesWithin g h (paint g h d w) w := by
  filter_upwards with v hv
  have h₀:v∈zone g d w:=by_contra fun h=>hv (ite_eq_right h)
  exact ⟨h₀.1,⟨ho.trans_lt h₀.2.1.1,h₀.2.1.2⟩,h₀.2.2.1,fun h=>(h.not_gt h₀.2.1.1).elim⟩

lemma unchanged (d w:I) (v:T) (hv:v.1<lowerCut g ∨ v.2.1<lowerCut g) :
    paint g h d w v=h v :=
  ite_eq_right (fun he=>hv.elim (fun h=>h.not_gt he.1.1) (fun h=>h.not_gt he.2.1.1))

lemma unchanged_low (hm:Copies g h) (d w:I) : Copies g (paint g h d w) :=
  hm.mono fun v hv hu=>(unchanged d w v hu).trans (hv hu)

lemma same_inside (hw:i≤d) (g h:Rule) (w:I) :
    piece g (paint g h d w) i=piece g h i := by
  ext v
  by_cases hv:v∈zone g d w
  · have hu : v ∉ Large.region g i ×ˢ Large.region g i ×ˢ Large.region g i := by
      intro hx
      exact hv.2.2.2.elim (hx.1.2.trans_le hw).not_gt (fun h=>h.elim
        (hx.2.1.2.trans_le hw).not_gt (hx.2.2.2.trans_le hw).not_gt)
    exact iff_of_false (fun h=>hu h.2) (fun h=>hu h.2)
  simp only [piece,mem_inter_iff,mem_compl_iff,event,mem_setOf_eq,paint,ite_eq_right hv]

def Band (g h:Rule) (d:I) :=
  ∀ᵐ v:T,d<v.1 → v.2.1∈Strip.band g → lowerCut (flipOuter g)<v.2.2 → h v=true

lemma cross_up (c:Bare g h r l p) (hd:σ l ≤ d) : Band g h d :=
  c.cross.mono fun _ hv hx hy hz=>hv (hd.trans_lt hx) hy.1 hy.2 hz

lemma cross_paint (hm:Band g h d) (hd:d≤ i) (w:I) : Band g (paint g h d w) i := by
  filter_upwards [hm] with v hv hx hy hz
  rw [unchanged d w v (.inr hy.2)]
  exact hv (hd.trans_lt hx) hy hz

lemma realized (a:Source g r) (he:cEdge g r≤d) (hb:Band g h d) (hm:Copies g h)
    (w:I) : Form g (paint g h d w) d w := by
  have hq:=a.qedge.trans_le he
  filter_upwards [hb,hm,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
    a.upper)] with v hv hc hn hu hx hx' hy hy' hz hz' hd
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · rw [unchanged d w v (.inr h₀)]
    refine iff_of_false (fun h=>h ?_) (fun h=>(h₀.trans hq).not_gt h.1)
    rcases hd with h|h|h
    · exact hv h ⟨hy,h₀⟩ hz
    · exact ((h₀.trans hq).not_gt h).elim
    rw [hc (.inr h₀)]
    exact hu (he.trans_lt h) _ h₀ _ (lt_of_le_of_lt (lowerCut _).2.1 hx)
  have he' : v∈zone g d w := ⟨⟨hx,hx'⟩,⟨h₀,hy'⟩,⟨hz,hz'⟩,hd⟩
  simp [paint,he']

#print axioms realized
end Partition
end Colouring.Continuum.Residual.Arms.Step
