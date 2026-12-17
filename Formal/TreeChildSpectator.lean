module

public import TreeChildCosts
public import StrictSupportCube

@[expose] public section


/-! W03. The two exterior traces govern entire low sections. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open ResetData (inc outSet length)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Border g l)

lemma trace_last {x y : I} {g₀ : Rule} (ha : Alternating g₀) (hq : lowerCut g < σ l)
    (hz : ∀ᵐ z:I, z∈J g l → g₀ (x,y,z)≠true) : outDeg g₀ (x,y) ≤ l := by
  by_contra! h
  obtain ⟨z,hz',he⟩ := cut_low h
  obtain ⟨v,hv,_,hw⟩ := sample (max_lt hq hz') hz
  exact hw 0 ⟨(le_max_left _ _).trans_lt (hv 0).1,(hv 0).2⟩
    (Bool.le_iff_imp.mp (ha le_rfl le_rfl ((le_max_right _ _).trans (hv 0).1.le)) he)

def SpectatorL (g h : Rule) (l : I) (r : ℝ) :=
  ∀ᵐ v:T, v.1∈H g l r → v.2.1∈leftSet g l → v.2.2∈J g l →
    (h v ≠ true ↔ inDeg g v.2 ≤ l)
def SpectatorR (g h : Rule) (l : I) (r : ℝ) :=
  ∀ᵐ v:T, v.1∈J g l → v.2.1∈rightSet g l → v.2.2∈H g l r →
    (h v ≠ true ↔ outDeg g (v.1,v.2.1) ≤ l)

include a b c d
theorem spectator_left (h₁ : Forward g h l r) : SpectatorL g h l r := by
  have hc := border_costs a b c d.left d.right
  filter_upwards [h₁,c.blocks.residual,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (c.blocks.earlier a)),measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_before ((weak_bit c.blocks.meas c.blocks.opt).and
      ((at_first hc).and c.blocks.residual)))] with v hv hg hp hw hx hi hy
  constructor
  · intro hn
    have hu := hv hx hi.1 hy hn
    have hd : 1-q g ≤ D h v.2.1 v.2.2 := by
      rw [show q g=(lowerCut g:ℝ) from rfl,← length]
      apply len_ae
      filter_upwards [hu,hp,volume.ae_ne (σ l)] with z hz hz' hl he
      rcases lt_or_gt_of_ne hl with h|h
      · exact hz (.inl ⟨he,h⟩)
      exact hz' hi.1.1 hy.1 (hy.2.trans h) h
    apply trace_last (x:=v.2.2) (y:=v.2.1) (flipOuter_alt a.flat.alt)
      ((child_gap a c.blocks).1)
    filter_upwards [hw] with z hz he ht
    have hz' : z∈J g l := he
    have hw' := hz.1.1 ((hz.2.2 hz'.2 hi.1.2 hy.2).trans ht)
    linarith only [hw',hd,(hz.2.1 hz' hi.1).1 hi]
  intro hn ht
  exact cut_high (flipOuter_alt a.flat.alt) (x:=v.2.2) (y:=v.2.1) hn hx.1.2
    ((hg hx.1.2 hi.1.2 hy.2).symm.trans ht)

theorem spectator_right (h₁ : Backward g h l r) : SpectatorR g h l r := by
  have hc := border_costs a b c d.left d.right
  filter_upwards [h₁,c.blocks.residual,at_first (ae_before (c.blocks.upper_pin a)),
    at_first (ae_after ((weak_bit c.blocks.meas c.blocks.opt).and
      ((measurePreserving_snd.quasiMeasurePreserving.ae hc).and c.blocks.residual)))]
    with v hv hg hp hw hx hi hy
  constructor
  · intro hn
    have hu := hv hx hi.1 hy hn
    have hd : 1-q g ≤ N h v.1 v.2.1 := by
      rw [show q g=(lowerCut g:ℝ) from rfl,← length]
      apply len_ae
      filter_upwards [hu,hp,volume.ae_ne (σ l)] with z hz hz' hl he
      rcases lt_or_gt_of_ne hl with h|h
      · exact hz ⟨he,h⟩
      exact hz' h hx.1 hx.2 hi.1.1
    apply trace_last a.flat.alt (child_gap a c.blocks).1
    filter_upwards [hw] with z hz he ht
    have hw' := hz.1.1 ((hz.2.2 hx.2 hi.1.2 he.2).trans ht)
    linarith only [hw',hd,(hz.2.1 hi.1 he).2 hi]
  intro hn ht
  exact cut_high a.flat.alt hn hy.1.2 ((hg hx.2 hi.1.2 hy.1.2).symm.trans ht)

#print axioms spectator_left
#print axioms spectator_right
end Colouring.Continuum.Residual.Arms
