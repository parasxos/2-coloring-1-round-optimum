module

public import StrictMatchCell
public import StrictMatchTail

@[expose] public section


/-! K07. A strict nonzero margin controls every live column below the weighted prefix. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)


def slack (g : Rule) (r l : I) := (coreF g r-l-(q g-t g))/2

lemma slack_pos (hl : (l:ℝ)+(q g-t g)<coreF g r) : 0<slack g r l := by
  unfold slack
  linarith

lemma flat_margin {n d t q l x ε w z u F : ℝ} (he : u=1-q-F) (hz : z=(F-l-(q-t))/2)
    (hu : 0<u) (hq : t≤q) (hz' : 0<z) (hn : 1-x≤n) (hn' : n≤1-q)
    (hn₀ : n-l≤1) (hε : 0<ε) (hε' : 4*ε≤u*(1-l-x)) (hε'' : 4*ε≤u*z)
    (hw : w<ε) (hf : (u-ε)*(n-l) ≤ max (n-F) 0*(1-t-d)+w) : d<F-z := by
  by_contra! h
  have hc := mul_le_mul_of_nonneg_left hn₀ hε.le
  have hm := mul_le_mul_of_nonneg_left (show 1-t-d≤u+(q-t)+z by linarith only [h,he])
    (le_max_right (n-F) 0)
  have he' : u*(n-l) < max (n-F) 0*(u+(q-t)+z)+2*ε := by
    linarith only [hc,hw,hf,hm]
  rcases le_total n F with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul] at he'
    linarith only [he',hε',hε,mul_le_mul_of_nonneg_left hn hu.le]
  rw [max_eq_left (sub_nonneg.mpr h)] at he'
  have hb := mul_le_mul_of_nonneg_right (show n-F ≤ u by linarith only [hn',he])
    (add_nonneg (sub_nonneg.mpr hq) hz'.le)
  linarith only [hb,he',hε'',hε,congrArg (u*·) hz]

variable (hl : (l:ℝ)+(q g-t g)<coreF g r) (ht : Tail g 0 l)

include a hl c
omit hl in
lemma coverage (hr : cEdge g r < σ l) (d : Tail g 0 l) {ε : ℝ} (hε : 0<ε) :
    ∃ w v:I, w<σ l ∧ v<σ l ∧ (σ l:ℝ)-w<ε ∧ ∀ᵐ i:I, lowerCut g < i → v < i → i<σ l →
      ∀ᵐ x:I, lowerCut g<x → x<w → 1-q g-ε ≤ N h x i := by
  have hh : q g < (σ l:ℝ) := a.qedge.trans hr
  obtain ⟨w,hw,hw',hw''⟩ := regular_between (le_max_of_le_left (show 0≤q g from (lowerCut _).2.1))
    (max_lt hh (sub_lt_self _ hε)) (σ l).2.2 d.clean
  obtain ⟨hwq,hwe⟩ := max_lt_iff.mp hw
  obtain ⟨x₀,h₀,h₁,h₂⟩ := regular_between (show 0≤q g from (lowerCut _).2.1)
    (lt_min hh (lt_add_of_pos_right _ hε)) (min_le_of_left_le (σ l).2.2) (hw'' hwq hw')
  obtain ⟨hx,hx'⟩ := lt_min_iff.mp h₁
  obtain ⟨v,hv,hv'⟩ := h₂ (by simpa using h₀) hx
  refine ⟨w,v,hw',hv,by linarith only [hwe],?_⟩
  filter_upwards [ae_rev (cover a c)] with i hi hiq hiv hil
  filter_upwards [hi] with x he hxq hxw
  have h := he hxq (hxw.trans hw') hiq hil x₀
    (Bool.le_iff_imp.mp (a.pins.state.alt le_rfl hxw.le le_rfl) (hv' _ hiv hil))
  linarith only [h,hx']

include o ht
theorem witness (hj : lowerCut g<j) (hh : Hit g l j) (hy : y<σ l) (hj' : j<w) (hw : w≤σ l)
    {P : Pair → Prop} (hp : ∀ᵐ v:Pair, P v) :
    ∃ i j₀:I, cEdge g r < i ∧ y < i ∧ i<σ l ∧ j<j₀ ∧ j₀<w ∧
      P (i,j₀) ∧ Cell g h r l i j₀ ∧ D h i j₀<coreF g r-slack g r l ∧
      ∀ x:I, lowerCut g<x → g (x,i,j₀)=true := by
  obtain ⟨x,hx,hx',ha⟩ := hh
  have he := near_edge a hl
  have hu := a.positive
  have hz := slack_pos hl
  let ε := min (coreK g r*(1-(l:ℝ)-x)) (coreK g r*slack g r l) / 4
  have hε : 0<ε := div_pos (lt_min (mul_pos hu (sub_pos.mpr hx')) (mul_pos hu hz)) (by norm_num)
  obtain ⟨u₀,v,hu₀,hv,he',hh⟩ := coverage a c he ht hε
  obtain ⟨i,hi,hi',he₀,he₁⟩ := choose_rank
    (max_lt he (max_lt hy hv)) ((ae_fwd ((cells a c o).and hp)).and hh)
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨hi₂,hi₃⟩ := max_lt_iff.mp hi₁
  obtain ⟨k,hk,hk',hk₀,hk₁⟩ := choose_rank hj' he₀
  have hq := a.qedge.trans hi₀
  have ce := hk₀ hi₀ hi' (hj.trans hk) (hk'.trans_le hw)
  have hc := he₁ hq hi₃ hi'
  have hn : 1-(x:ℝ) ≤ N h i k := by
    rw [← length]
    refine len_ae (show Ioi x ≤ᵐ[volume] inc h i k from ?_)
    filter_upwards [ce.same,ce.free,volume.ae_ne (σ l)] with z hz hz' hu hx₀
    rcases lt_or_gt_of_ne hu with h|h
    · exact (hz h).trans (Bool.le_iff_imp.mp
        (a.pins.state.alt (le_of_lt (show x<z from hx₀)) le_rfl hk.le) (ha _ hq hi'))
    exact hz' h
  have he₂ := ce.fill u₀ hu₀.le ε hε.le hc
  have hd : D h i k<coreF g r-slack g r l := by
    refine flat_margin (u:=coreK g r) (by unfold coreK coreF;ring) rfl hu (show t g≤q g from a.pins.order.le) hz hn ce.high ?_ hε ?_ ?_ he' he₂
    · linarith only [ce.high,l.2.1,show 0≤q g from (lowerCut _).2.1]
    · unfold ε
      linarith only [min_le_left (coreK g r*(1-(l:ℝ)-x)) (coreK g r*slack g r l)]
    · unfold ε
      linarith only [min_le_right (coreK g r*(1-(l:ℝ)-x)) (coreK g r*slack g r l)]
  refine ⟨i,k,hi₀,hi₂,hi',hk,hk',hk₁,ce,hd,?_⟩
  intro z hz'
  obtain ⟨y,hy,hy',hs,hf⟩ := choose_rank (lt_min hz' (hq.trans hi'))
    (ce.same.and (ce.force (hd.trans (sub_lt_self _ hz))))
  obtain ⟨hy₀,hy₁⟩ := lt_min_iff.mp hy'
  exact Bool.le_iff_imp.mp (a.pins.state.alt hy₀.le le_rfl le_rfl) ((hs hy₁).symm.trans (hf hy))

#print axioms witness



end Colouring.Continuum.Residual.Arms.Step
