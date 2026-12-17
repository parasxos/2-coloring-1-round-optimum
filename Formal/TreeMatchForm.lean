module

public import TreeMatchBare

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}


/-! K07. A single strip has a common formula whether it is part of
the optimizing partition or a comparison trial. -/
namespace Partition

def Copies (g h:Rule) := ∀ᵐ v:T,v.1<lowerCut g ∨ v.2.1<lowerCut g → h v=g v
def Form (g h:Rule) (d w:I) := ∀ᵐ v:T, lowerCut g<v.1 → v.1<w →
    lowerCut (flipOuter g)<v.2.1 → v.2.1<w →
    lowerCut (flipOuter g)<v.2.2 → v.2.2<w →
    (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2) → (h v ≠ true ↔ d<v.2.1 ∧ v.2.2<d)

lemma copies (c:Bare g h r l p) : Copies g h := by
  filter_upwards [c.idle] with v hv h
  exact hv (.inl (fun u=>h.elim (fun h=>h.not_gt u.1) (fun h=>h.not_gt u.2.1)))

variable (a:Source g r)
include a
lemma actual (c:Bare g h r l p) (hI:Interior p l) (k:Slab p l d w) :
    Form g h d w := by

  have hd := (c.span a).trans k.low
  have hq := a.qedge.trans_le hd
  have mx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume := measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume := measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [c.cross,c.idle,c.cube,c.wing,mx.quasiMeasurePreserving.ae k.on,
    mx.quasiMeasurePreserving.ae hI,my.quasiMeasurePreserving.ae hI,
    my.quasiMeasurePreserving.ae k.on,my.quasiMeasurePreserving.ae k.clean,
    my.quasiMeasurePreserving.ae (volume.ae_ne d),my.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),mz.quasiMeasurePreserving.ae a.upper]
    with v hc hi hh hw h₁ hi₁ hi₂ h₂ hb hn hy hz hu hx hx' ht hy' ht' _ ho
  rcases lt_or_gt_of_ne hy with he|he
  · refine iff_of_false (fun h => h ?_) fun h => he.not_gt (hq.trans h.1)
    rcases ho with h|h|h
    · exact hc (k.low.trans_lt h) ht he ht'
    · exact (he.not_gt (hq.trans h)).elim
    rw [hi (.inl (fun h => he.not_gt h.2.1))]
    exact hu (hd.trans_lt h) _ he _ ((lowerCut g).2.1.trans_lt hx)
  rcases lt_or_gt_of_ne hz with hz'|hz'
  · have hr : d<v.1 ∨ d<v.2.1 := ho.elim Or.inl (fun h => .inr
      (h.resolve_right (hz'.trans hq).not_gt))
    rw [ne_eq,hw hx he ht' hz' (hr.imp k.low.trans_lt k.low.trans_lt)]
    rcases lt_or_gt_of_ne hn with h|h
    · have h₀ := hr.resolve_right h.not_gt
      rw [(h₁ h₀ hx').1]
      exact iff_of_false (fun hn => hn ⟨k.low.trans_lt h₀,h⟩) (fun hn => h.not_gt hn.1)
    refine iff_of_true ?_ ⟨h,hz'.trans hq⟩
    intro ht
    by_cases h₀ : d<v.1
    · rw [(h₁ h₀ hx').1] at ht
      exact h.not_gt ht.2
    exact h₀ (lt_trans h (lt_trans ht.2 (hi₁ ht.1).2.1))
  rw [hh hx he hz' (ho.imp k.low.trans_lt (Or.imp k.low.trans_lt k.low.trans_lt))]
  rcases lt_or_gt_of_ne hn with h|h
  · refine iff_of_false ?_ (fun hv => h.not_gt hv.1)
    rintro ⟨hl,hh',hv⟩
    have hp := hb hl h
    have hp' := (hi₂ hl).2.1
    exact ho.elim (hh'.trans_le hp).not_gt fun he =>
      he.elim h.not_gt (hv.trans (hp'.trans h)).not_gt
  rw [(h₂ h hy').1,(h₂ h hy').2]
  exact ⟨fun hh => ⟨h,hh.2.2⟩,fun hh => ⟨k.low.trans_lt h,hx',hh.2⟩⟩

theorem access (hm:Copies g h) : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true := by
  filter_upwards [hm,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_before (a.pins.first))] with v hv he hx hy
  rw [hv (.inr hy.1.2)]
  obtain ⟨z,_,hz,hz'⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (show 0<t g from a.pins.state.pos.trans a.pins.state.right)
    (lowerCut (flipOuter g)).2.2 he
  exact Bool.le_iff_imp.mp (a.pins.state.alt (le_trans (show z≤lowerCut (flipOuter g) from hz.le) hx.le)
    le_rfl le_rfl) ((hz' hz).mpr ⟨hy.1.2,hy.2⟩)

lemma low_first (hm:Copies g h) (hd:cEdge g r≤d) : ∀ᵐ v:T, lowerCut (flipOuter g)<v.1 → v.1<lowerCut g →
    (d<v.2.1 ∨ d<v.2.2) →
    (h v ≠ true ↔ d<v.2.1 ∨ gate g v.1 v.2.1 ∧ d<v.2.2) := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [hm,a.exterior,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))),
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.pins.state.alt).measurable)]
    with v he hu hn' hn hx hx' hz
  by_cases hh : d<v.2.1
  · refine iff_of_true ?_ (.inl hh)
    rw [he (.inl hx')]
    intro hh'
    exact (a.bound hx').not_ge (le_trans ((hd.trans_lt hh).le.trans
      (threshold_of_bit a.pins.state.alt hh')) (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hn')))
  have hc := hz.resolve_left hh
  rw [he (.inl hx'),ne_eq,hu hx' (hd.trans_lt hc)]
  exact ⟨fun h => .inr ⟨⟨⟨hx,hx'⟩,lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩,hc⟩,
    fun h => (h.resolve_left hh).1.2.not_gt⟩

theorem difference (hm:Copies g h) (hd:cEdge g r≤d) (hw:d<w) (hF:Form g h d w) : piece g h w \ piece g h d =ᵐ[volume] midSet g d w ∪ endSet g d w := by
  have hq := a.qedge.trans_le (hd)
  have ht := a.pins.order.le.trans_lt hq
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [low_first a hm hd,hF,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne d),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    my.quasiMeasurePreserving.ae (volume.ae_ne d),mz.quasiMeasurePreserving.ae (volume.ae_ne d)]
    with v hb hh hx hn hy hz
  have hv : v.1 ∈ tailSet g w → v.2.1 ∈ tailSet g w → v.2.2 ∈ tailSet g w →
      (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2) →
      (h v ≠ true ↔ d<v.2.1 ∧ v.2.2<d ∨ gate g v.1 v.2.1 ∧ d<v.2.2) := by
    intro h₁ h₂ h₃ he
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [hb h₁.1 hl (he.resolve_left (hl.trans hq).not_gt)]
      refine ⟨?_,fun h => h.imp_left And.left⟩
      rintro (h|h)
      · rcases lt_or_gt_of_ne hz with h'|h'
        · exact .inl ⟨h,h'⟩
        exact .inr ⟨⟨⟨h₁.1,hl⟩,lt_of_le_of_lt (show upperTrace g v.1 ≤ cEdge g r from
          (a.bound hl).le) ((hd).trans_lt h)⟩,h'⟩
      exact .inr h
    rw [hh hl h₁.2 h₂.1 h₂.2 h₃.1 h₃.2 he]
    exact ⟨Or.inl,fun h => h.resolve_right fun he => hl.not_gt he.1.1.2⟩
  constructor
  · intro hm
    obtain ⟨hh,h₁,h₂,h₃⟩ := hm.1
    have hu : d<v.1 ∨ d<v.2.1 ∨ d<v.2.2 := by
      by_contra! h
      exact hm.2 ⟨hh,⟨h₁.1,lt_of_le_of_ne h.1 hx⟩,⟨h₂.1,lt_of_le_of_ne h.2.1 hy⟩,
        h₃.1,lt_of_le_of_ne h.2.2 hz⟩
    rcases (hv h₁ h₂ h₃ hu).mp hh with h|h
    · exact .inl ⟨h₁,⟨h.1,h₂.2⟩,h₃.1,h.2⟩
    exact .inr ⟨⟨h.1,h₂.2⟩,h.2,h₃.2⟩
  rintro (h|h)
  · have h₂ : v.2.1 ∈ tailSet g w := ⟨ht.trans h.2.1.1,h.2.1.2⟩
    have h₃ : v.2.2 ∈ tailSet g w := ⟨h.2.2.1,h.2.2.2.trans hw⟩
    have he := (hv h.1 h₂ h₃ (.inr (.inl h.2.1.1))).mpr (.inl ⟨h.2.1.1,h.2.2.2⟩)
    exact ⟨⟨he,h.1,h₂,h₃⟩,fun h' => h.2.1.1.not_gt h'.2.2.1.2⟩
  have h₁ : v.1 ∈ tailSet g w := ⟨h.1.1.1.1,h.1.1.1.2.trans (hq.trans hw)⟩
  have h₂ : v.2.1 ∈ tailSet g w := ⟨a.pins.order.le.trans_lt h.1.1.high,h.1.2⟩
  have h₃ : v.2.2 ∈ tailSet g w := ⟨ht.trans h.2.1,h.2.2⟩
  have he := (hv h₁ h₂ h₃ (.inr (.inr h.2.1))).mpr (.inr ⟨h.1.1,h.2.1⟩)
  exact ⟨⟨he,h₁,h₂,h₃⟩,fun h' => h.2.1.not_gt h'.2.2.2.2⟩

#print axioms actual
#print axioms difference
end Partition
end Colouring.Continuum.Residual.Arms.Step
