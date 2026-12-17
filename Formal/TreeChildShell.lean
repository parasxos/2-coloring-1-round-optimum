module

public import TreeChildInside
public import TreeLargeBlocks

@[expose] public section


/-! W03. The unchanged shell in the converted optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ} {r : ℝ} {ρ : I → I}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r) (d : Turn (H g l r) ρ)

abbrev E₁ (l w : I) := Ioo (σ l) w

structure Last (p : Blocks) (l w : I) (i : I) : Prop where
  neq : i≠w
  base : i∈E₁ l w → p.lo i=σ l ∧ p.hi i=w
  above : w < i → w≤p.lo i ∧ i<p.hi i

structure Shell (g h : Rule) (l w : I) (p : Blocks) (v:T) : Prop extends Pins.Outer g h l v where
  early : σ l < v.1 → v.2.1∈J g l → small g < v.2.2 → h v=true
  late : lowerCut g < v.1 → v.2.1∈J g l → σ l < v.2.2 → h v=true
  wing : v.1 ∈ Ioo (lowerCut g) w → σ l < v.2.1 → v.2.2∈Strip.band g → h v≠true
  P : lowerCut g < v.1 → σ l < v.2.1 → lowerCut g < v.2.2 →
    (h v ≠ true ↔ v.1 < p.hi v.2.1 ∧ v.2.2 < p.lo v.2.1)

structure Board (g h : Rule) (l w : I) (p : Blocks) (r : ℝ) (ρ : I → I) : Prop where
  sel : Selected g
  meas : Measurable h
  opt : Tree.Best 1 (event h)
  order : lowerCut g < σ l
  last : σ l < w
  bounds : r ≤ Strip.L g l
  geometry : ∀ᵐ i, Last p l w i
  shell : ∀ᵐ v:T, Shell g h l w p v
  inner : ∀ᵐ v:T, Inner g h l r ρ v
  forward : Forward g h l r
  backward : Backward g h l r

include a b c
theorem shell_pins (hw : σ l < w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ v:T, Shell g h l w p v := by
  have ht := a.term.sel.orient
  filter_upwards [Pins.outer a b c,c.blocks.earlier a,c.blocks.upper_pin a,
    c.blocks.wing,c.blocks.cube,measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.blocks.interior,
    measurePreserving_fst.quasiMeasurePreserving.ae hu,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (volume.ae_ne (lowerCut g)))] with v ho he hp hn hc hi hw hy
  refine ⟨ho,?_,fun h h' hy => he h h'.1 (h'.2.trans hy) hy,?_,?_⟩
  · intro hx h hy'
    rcases lt_or_gt_of_ne hy with hz|hz
    · exact (hn ((child_gap a c.blocks).1.trans hx) h.1 hy' hz (.inl hx)).mpr
        ⟨hx,h.2.trans_le (hi hx).1⟩
    exact hp hx h.1 h.2 hz
  · intro hx hi hh h
    obtain ⟨hz,h'⟩ := (hn hx.1 ((child_gap a c.blocks).1.trans hi) hh.1 hh.2 (.inr hi)).mp h
    rw [(hw hz hx.2).1] at h'
    exact hi.not_gt h'
  intro hx hi hy
  rw [hc hx ((child_gap a c.blocks).1.trans hi) hy (.inr (.inl hi)),and_iff_right hi]

include u d
theorem convert_shell (hw : σ l < w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ v:T, Shell g (converted g h l ρ) l w p v := by
  have hs := (u.gates d).switch_pres
  have ht := a.term.sel.orient
  have hq := (child_gap a c.blocks).1
  have hp := d.superset (H_J g l r)
  have he (z : I) (hz : z < lowerCut g) : ρ z=z := d.fix _ fun h => hz.not_gt h.1.1
  have hi (z : I) (hz : σ l < z) : ρ z=z := d.fix _ fun h => hz.not_gt h.1.2
  have hh (z : I) (hz : lowerCut g < z) : lowerCut g < ρ z :=
    (d.superset (show H g l r ⊆ Ioi (lowerCut g) from fun _ h => h.1.1) z).mpr hz
  filter_upwards [hs.quasiMeasurePreserving.ae (shell_pins a b c hw hu),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae
      (c.blocks.blocks.interior.and (hu.and (volume.ae_ne w))))]
    with v hv hg
  let i := choose (rightSet g l) ρ v.1 v.2.1
  change Shell g h l w p (ρ v.1,i,v.2.2) at hv
  have hf (hz : v.2.1 < lowerCut g) : i=v.2.1 := by simp [i,choose,he _ hz]
  have hb (hz : σ l < v.2.1) : i=v.2.1 := by simp [i,choose,hi _ hz]
  have hJ (hz : v.2.1∈J g l) : i∈J g l := by
    unfold i choose
    split
    · exact (hp _).mpr hz
    exact hz
  have hQ (hz : lowerCut g < v.2.1) : lowerCut g < i := by
    unfold i choose
    split
    · exact hh _ hz
    exact hz
  have hT (hz : small g < v.2.1) : small g < i := by
    by_cases h : v.2.1∈H g l r
    · exact ht.trans_lt (hQ h.1.1)
    simpa only [i,choose,d.fix _ h,ite_self] using hz
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact fun x y => hv.low (by rw [he _ (x.trans_le ht)];exact x) ((hf y).trans_lt y)
  · intro x y
    have hh' : small g < ρ v.1 := by
      by_cases h : v.1∈H g l r
      · exact ht.trans_lt (hh _ h.1.1)
      rwa [d.fix _ h]
    exact hv.fill hh' ((hf (y.trans_le ht)).trans_lt y)
  · exact fun x y => hv.stop ((he _ x).trans_lt x) (hQ y)
  · exact fun x y => hv.last (hT x) y
  · exact fun x y => hv.high ((hf x).trans_lt x) y
  · exact fun x y z => hv.upper ((hi _ x).symm ▸ x) ((hf y.2).symm ▸ y) z
  · exact fun x y z => hv.early ((hi _ x).symm ▸ x) (hJ y) z
  · exact fun x y z => hv.late (hh _ x) (hJ y) z
  · intro x y z
    have he' : ρ v.1 < w := (d.superset (show H g l r ⊆ Iio w from
      fun _ h => h.1.2.trans hw) v.1).mpr x.2
    exact hv.wing ⟨hh _ x.1,he'⟩ ((hb y).symm ▸ y) z
  intro x y z
  have hhi : σ l < p.hi v.2.1 := y.trans (hg.1 y).2.2.1
  have h' := hv.P (hh _ x) ((hb y).symm ▸ y) z
  dsimp only at h'
  change h (ρ v.1,i,v.2.2) ≠ true ↔ _
  rw [hb y] at h' ⊢
  exact h'.trans (and_congr_left' (d.superset (show H g l r ⊆ Iio (p.hi v.2.1)
    from fun _ h => h.1.2.trans hhi) v.1))

theorem board (hw : σ l < w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    Board g (converted g h l ρ) l w p r ρ := by
  have hd := converted_best a b c u d
  refine ⟨a.term.sel,hd.1,hd.2,(child_gap a c.blocks).1,hw,u.size,?_,convert_shell a b c u d hw hu,
    convert_inner a b c u d,convert_forward a b c u d,convert_backward a b c u d⟩
  filter_upwards [hu,volume.ae_ne w,c.blocks.blocks.interior,c.blocks.blocks.above_edge hw hu]
    with i hi hn hv ht
  exact ⟨hn,fun h => hi h.1 h.2,fun h => ⟨(ht h).1,(hv (hw.trans h)).2.2.1⟩⟩

#print axioms board
end Colouring.Continuum.Residual.Arms
