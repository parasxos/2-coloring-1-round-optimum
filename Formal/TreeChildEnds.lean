module

public import TreeChildInside
public import StrictSupportEdges

@[expose] public section


/-! W03. Full columns and rows are filled in the one-sided limits.
The proof uses only the actual parent response at strict inequalities. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open ResetData (inc outSet length)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ} {ρ : I → I}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r)

include a b c u
theorem tiny_pair : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (N h v.1 v.2<t g → 1-q g ≤ D h v.1 v.2) ∧
    (D h v.1 v.2<q g → 1-q g ≤ N h v.1 v.2) := by
  have hh := pair_data a b c
  have he := edges_cash a b c u.toBorder
  filter_upwards [ae_after (measurePreserving_snd.quasiMeasurePreserving.ae hh),
    ae_before (at_first hh),ae_after (weak_bit c.blocks.meas c.blocks.opt),
    ae_before (weak_bit c.blocks.meas c.blocks.opt),he] with v ho hi hw hv hp hx hy
  constructor
  · intro hn
    rw [show q g=(lowerCut g:ℝ) from rfl,← length]
    apply len_ae
    filter_upwards [ho,hw,(hp hx hy).2.2.2,volume.ae_ne (σ l)] with z hz ht he h' hq
    rcases lt_or_gt_of_ne h' with hh|hh
    · by_contra ht'
      have hd : D h v.2 z ≤ 1-t g := by
        rw [show t g=(small g:ℝ) from rfl,← length]
        exact len_ae (hz hy ⟨hq,hh⟩).out_small
      linarith only [hn,hd,ht.2 ht']
    exact he hh
  intro hd
  rw [show q g=(lowerCut g:ℝ) from rfl,← length]
  apply len_ae
  filter_upwards [hi,hv,(hp hx hy).2.2.1,volume.ae_ne (σ l)] with z hz ht he h' hq
  rcases lt_or_gt_of_ne h' with hh|hh
  · by_contra ht'
    have hn : N h z v.1 ≤ 1-q g := by
      rw [show q g=(lowerCut g:ℝ) from rfl,← length]
      exact len_ae (hz ⟨hq,hh⟩ hx).inc_small
    linarith only [hn,hd,ht.2 ht']
  exact he hh

theorem tiny_fill : ∀ᵐ v:Pair,
    (v.1∈H g l r → v.2∈J g l → 1-q g-inMiss g l v.1 v.2<t g →
      incomingTrace g l v=1) ∧
    (v.1∈J g l → v.2∈H g l r → 1-q g-outMiss g l v.1 v.2<q g →
      outgoingTrace g l v=1) := by
  have hh := border_costs a b c u.left u.right
  filter_upwards [pair_data a b c,supported_out a b c u.toBorder,tiny_pair a b c u,
    ae_before ((at_first hh).and (c.blocks.residual.and (weak_bit c.blocks.meas c.blocks.opt))),
    ae_after ((measurePreserving_snd.quasiMeasurePreserving.ae hh).and
      (c.blocks.residual.and (weak_bit c.blocks.meas c.blocks.opt)))] with v hp hs hv hi ho
  constructor
  · intro hx hy hn
    have hd := (hv hx.1 hy).1 ((hp hx.1 hy).inc_eq.trans_lt hn)
    have ht : inDeg g v ≤ l := by
      apply trace_last (x:=v.2) (y:=v.1) (flipOuter_alt a.flat.alt) (child_gap a c.blocks).1
      filter_upwards [hi] with z hz he ht
      have hh := hz.2.2.1 ((hz.2.1 he.2 hx.1.2 hy.2).trans ht)
      linarith only [hd,hh,(hz.1 he hx.1).1 (u.sb hx)]
    exact indicator_of_mem (show v∈{p | inDeg g p≤l} from ht) _
  intro hx hy hd
  have hn := (hv hx hy.1).2 ((hs hx (u.sb hy)).trans_lt hd)
  have ht : outDeg g v ≤ l := by
    apply trace_last a.flat.alt (child_gap a c.blocks).1
    filter_upwards [ho] with z hz he ht
    have hh := hz.2.2.1 ((hz.2.1 hx.2 hy.1.2 he.2).trans ht)
    linarith only [hn,hh,(hz.1 hy.1 he).2 (u.sa hy)]
  exact indicator_of_mem (show v∈{p | outDeg g p≤l} from ht) _

#print axioms tiny_fill
end Colouring.Continuum.Residual.Arms
