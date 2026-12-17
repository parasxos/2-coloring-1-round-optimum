module

public import SharpMatchSlab

@[expose] public section


/-! K09. The upper endpoint actions determine all gains in a pure
weighted prefix. No additional unobserved strips are assumed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
include a


variable (c:Fresh g h r l p) (k:Slab p l d w)
include c
theorem entry : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true := by
  filter_upwards [c.idle,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_before (a.pins.first))] with v hv he hx hy
  rw [hv (.inl (fun h => hy.1.2.not_gt h.2.1))]
  obtain ⟨z,_,hz,hz'⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (show 0<t g from a.pins.state.pos.trans a.pins.state.right)
    (lowerCut (flipOuter g)).2.2 he
  exact Bool.le_iff_imp.mp (a.pins.state.alt (le_trans (show z≤lowerCut (flipOuter g) from hz.le) hx.le)
    le_rfl le_rfl) ((hz' hz).mpr ⟨hy.1.2,hy.2⟩)

include k
lemma slab_edge : cEdge g r ≤ d :=
  le_trans (show cEdge g r≤σ l from by
    change (cEdge g r:ℝ)≤1-(l:ℝ)
    rw [a.edge]
    have hm:=c.size
    unfold coreF at hm
    linarith only [hm]) k.low

lemma bad_first : ∀ᵐ v:T, lowerCut (flipOuter g)<v.1 → v.1<lowerCut g →
    (d<v.2.1 ∨ d<v.2.2) →
    (h v ≠ true ↔ d<v.2.1 ∨ gate g v.1 v.2.1 ∧ d<v.2.2) := by
  have hd := slab_edge a c k
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [c.idle,a.exterior,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))),
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.pins.state.alt).measurable)]
    with v he hu hn' hn hx hx' hz
  by_cases hh : d<v.2.1
  · refine iff_of_true ?_ (.inl hh)
    rw [he (.inl (fun h => hx'.not_gt h.1))]
    intro hh'
    exact (a.bound hx').not_ge (le_trans ((hd.trans_lt hh).le.trans
      (threshold_of_bit a.pins.state.alt hh')) (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hn')))
  have hc := hz.resolve_left hh
  rw [he (.inl (fun h => hx'.not_gt h.1)),ne_eq,hu hx' (hd.trans_lt hc)]
  exact ⟨fun h => .inr ⟨⟨⟨hx,hx'⟩,lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩,hc⟩,
    fun h => (h.resolve_left hh).1.2.not_gt⟩

lemma high_first : ∀ᵐ v:T, lowerCut g<v.1 → v.1<w →
    lowerCut (flipOuter g)<v.2.1 → v.2.1<w → lowerCut (flipOuter g)<v.2.2 →
    (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2) → (h v ≠ true ↔ d<v.2.1 ∧ v.2.2<d) := by
  have hd := slab_edge a c k
  have hq := a.qedge.trans_le hd
  have mx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume := measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume := measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [c.cross,c.idle,c.cube,c.wing,mx.quasiMeasurePreserving.ae k.on,
    mx.quasiMeasurePreserving.ae c.blocks.interior,my.quasiMeasurePreserving.ae c.blocks.interior,
    my.quasiMeasurePreserving.ae k.on,my.quasiMeasurePreserving.ae k.clean,
    my.quasiMeasurePreserving.ae (volume.ae_ne d),my.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),mz.quasiMeasurePreserving.ae a.upper]
    with v hc hi hh hw h₁ hi₁ hi₂ h₂ hb hn hy hz hu hx hx' ht hy' ht' ho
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

theorem single_diff : piece g h w \ piece g h d =ᵐ[volume] midSet g d w ∪ endSet g d w := by
  have hq := a.qedge.trans_le (slab_edge a c k)
  have ht := a.pins.order.le.trans_lt hq
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [bad_first a c k,high_first a c k,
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
          (a.bound hl).le) ((slab_edge a c k).trans_lt h)⟩,h'⟩
      exact .inr h
    rw [hh hl h₁.2 h₂.1 h₂.2 h₃.1 he]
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
    have h₃ : v.2.2 ∈ tailSet g w := ⟨h.2.2.1,h.2.2.2.trans k.span⟩
    have he := (hv h.1 h₂ h₃ (.inr (.inl h.2.1.1))).mpr (.inl ⟨h.2.1.1,h.2.2.2⟩)
    exact ⟨⟨he,h.1,h₂,h₃⟩,fun h' => h.2.1.1.not_gt h'.2.2.1.2⟩
  have h₁ : v.1 ∈ tailSet g w := ⟨h.1.1.1.1,h.1.1.1.2.trans (hq.trans k.span)⟩
  have h₂ : v.2.1 ∈ tailSet g w := ⟨a.pins.order.le.trans_lt h.1.1.high,h.1.2⟩
  have h₃ : v.2.2 ∈ tailSet g w := ⟨ht.trans h.2.1,h.2.2⟩
  have he := (hv h₁ h₂ h₃ (.inr (.inr h.2.1))).mpr (.inr ⟨h.1.1,h.2.1⟩)
  exact ⟨⟨he,h₁,h₂,h₃⟩,fun h' => h.2.1.not_gt h'.2.2.2.2⟩

theorem slab_score :
    accrued g h r w - accrued g h r d = prim g r w - prim g r d +
      ((w:ℝ)-d)^2*((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*((w:ℝ)-d)/3) :=
  slab_score_cross a c.meas (a.pins.order.le.trans (a.qedge.le.trans (slab_edge a c k))) k.span.le
    ((slab_edge a c k).trans k.span.le) (entry a c) (single_diff a c k)

omit k
open WeightedLayer (plateauLength)
lemma from_boundary (n : ℕ) (hd : σ l ≤ d) (he : Boundary p l d)
    (hn : 1-(d:ℝ) ≤ n*plateauLength (flipOuter g)) :
    accrued g h r 1 = accrued g h r d + prim g r 1 - prim g r d +
      (1-(d:ℝ))*plateauLength (flipOuter g)*
      ((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*plateauLength (flipOuter g)/3) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp
  | succ n ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with h|h
    · rw [h];simp
    obtain ⟨w,k,hk⟩ := next_block c.blocks hd he h
    have hu := slab_score a c k
    rw [hk] at hu
    push_cast at hn
    rw [ih (hd.trans k.span.le) k.next (by linarith only [hn,hk]),eq_add_of_sub_eq hu]
    linarith only [congrArg (fun x:ℝ => x*plateauLength (flipOuter g)*
        ((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*plateauLength (flipOuter g)/3)) hk]

theorem total_prefix :
    priceAt (rev h) (Ioo (endT g) 1) (1+(r:ℝ)-2*t g) =
      priceAt (rev h) (Ioo (endT g) (σ l)) (1+(r:ℝ)-2*t g)+prim g r 1-prim g r (σ l)
       + (l:ℝ)*plateauLength (flipOuter g)*
      ((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*plateauLength (flipOuter g)/3) := by
  rcases l.2.1.eq_or_lt with hl|hl
  · have h₀:l=0:=Subtype.ext hl.symm
    rw [h₀];simp
  have hp:0<plateauLength (flipOuter g):=by
    obtain ⟨y,hy,_,he⟩:=choose_rank (show σ l<1 from by
      change 1-(l:ℝ)<1
      linarith only [hl]) c.blocks.interior
    obtain ⟨_,h₁,h₂,h₃⟩:=he hy
    exact (sub_pos.mpr (show (p.lo y:ℝ)<p.hi y from h₁.trans h₂)).trans_eq h₃
  obtain ⟨n,hn⟩:=exists_nat_gt ((l:ℝ)/plateauLength (flipOuter g))
  have he : Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  have hl' : 1-(σ l:ℝ) = l := by simp
  have hi:=from_boundary a c n le_rfl he (by rw [hl']; exact ((div_lt_iff₀ hp).mp hn).le)
  rw [hl'] at hi
  exact hi

#print axioms total_prefix
end Colouring.Continuum.Residual.Arms.Step
