module

public import StrictMatchClear
public import SharpMatchCap

@[expose] public section


/-! K07. Comparing successive incoming widths rules out every positive block of full rows. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData (length)
variable (a:Source g r) (hl:cEdge g r<σ l)
include a hl
lemma no_rows (hp:rows g l<coreK g r) (hv:coreK g r<cols g l) :
    rows g l=0 := by
  obtain ⟨z₀,h₀,he⟩:=near a hl hp
  obtain ⟨w,z₁,hw,h₁,hf⟩:=tall a hl hv
  have hd : ∀ᵐ v:Pair,v.1<σ l → z₀<v.2 → z₁<v.2 → D g v.1 v.2≤1-(w:ℝ) := by
    filter_upwards [ae_after a.pins.state.sign,
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd a.full)] with v h h' hy hz hz'
    rw [←length]
    apply len_ae
    filter_upwards [h,h',volume.ae_ne w] with x hx hx' hn hb
    rcases lt_or_gt_of_ne hn with h|h
    · have h₃ : N g v.1 v.2+D g v.2 x≤1-(r:ℝ):=hx.mp hb
      have h₄:=he _ _ hy hz
      unfold coreF at h₄
      linarith only [h₃,h₄,hx' (hf _ _ hz' h)]
    exact h
  have hh : ∀ᵐ v:T, lowerCut g<v.1 → v.2.1<σ l → z₀<v.2.2 → z₁<v.2.2 → g v=true := by
    filter_upwards [a.pins.state.sign,at_first a.incoming,
      measurePreserving_snd.quasiMeasurePreserving.ae hd] with v hv h₁ h₂ hx hy hz hz'
    apply hv.mpr
    change N g v.1 v.2.1+D g v.2.1 v.2.2≤1-(r:ℝ)
    linarith only [h₁ hx,h₂ hy hz hz',a.edge,show (cEdge g r:ℝ)<w from hw]
  rw [Measure.volume_eq_prod] at hh
  have hn : volume (F g l)=0 := by
    by_contra hn
    obtain ⟨x,hx,hx'⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae hn
      (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hh))
    obtain ⟨z,hz,hz',hz''⟩:=choose_rank (max_lt (a.qedge.trans hl) (max_lt h₀ h₁)) (ae_rev hx')
    obtain ⟨hzq,hz₀,hz₁⟩ : lowerCut g<z ∧ z₀<z ∧ z₁<z := by simpa only [max_lt_iff] using hz
    obtain ⟨y,hy,hy',hy''⟩:=choose_rank (row_full a.pins.state.alt hx (show z∈J g l from ⟨hzq,hz'⟩)) hz''
    exact hy.not_ge (threshold_of_bit a.pins.state.alt (hy'' hx.1.1 hy' hz₀ hz₁))
  exact show (volume (F g l)).toReal=0 by rw [hn]; rfl

lemma clean_tail (hp:rows g l=0) : Tail g 0 l := by
  have hg := a.pins.state.meas
  have ha := a.pins.state.alt
  have hc := core_le a hl
  have h₀ : rows g l < Strip.L g l := by
    rw [hp,span_id a]; exact add_pos a.positive (sub_pos.mpr hl)
  refine ⟨?_,missing_hole hg ha hc (missing_pos hg hc h₀)⟩
  filter_upwards with y _ hy
  filter_upwards with z hz hz'
  rw [add_zero] at hz
  have he : l < outDeg g (z,y) := by
    by_contra! h
    have hs := row_location hg ha (out_support ha (i:=lowerCut g) ⟨hz,hz'⟩ hy h)
    change (z:ℝ)-q g ≤ rows g l at hs
    linarith only [hs,hp,hz]
  obtain ⟨w,hw,ht⟩ := cut_low he
  exact ⟨w,hw,fun x hx _ => Bool.le_iff_imp.mp (ha le_rfl le_rfl hx.le) ht⟩

#print axioms no_rows
#print axioms clean_tail

end Colouring.Continuum.Residual.Arms.Step
