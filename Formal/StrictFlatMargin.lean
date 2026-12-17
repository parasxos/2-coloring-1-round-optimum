module

public import StrictFlatEntry

@[expose] public section


/-! A14. Use the slack in the length condition to separate all hit columns from the lower cutoff. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


def slack (g : Rule) (l : I) := (t g-l-(q g-t g))/2

lemma slack_pos (hl : (l:ℝ)+(q g-t g)<t g) : 0<slack g l := by
  unfold slack
  linarith

lemma flat_margin {n d t q l x ε w z u : ℝ} (he : u=1-q-t) (hz : z=(t-l-(q-t))/2)
    (hu : 0<u) (hq : t≤q) (hz' : 0<z) (hn : 1-x≤n) (hn' : n≤1-q)
    (hn₀ : n-l≤1) (hε : 0<ε) (hε' : 4*ε≤u*(1-l-x)) (hε'' : 4*ε≤u*z)
    (hw : w<ε) (hf : (u-ε)*(n-l) ≤ max (n-t) 0*(1-t-d)+w) : d<t-z := by
  by_contra! h
  have hc := mul_le_mul_of_nonneg_left hn₀ hε.le
  have hm := mul_le_mul_of_nonneg_left (show 1-t-d≤u+(q-t)+z by linarith only [h,he])
    (le_max_right (n-t) 0)
  have he' : u*(n-l) < max (n-t) 0*(u+(q-t)+z)+2*ε := by
    linarith only [hc,hw,hf,hm]
  rcases le_total n t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul] at he'
    linarith only [he',hε',hε,mul_le_mul_of_nonneg_left hn hu.le]
  rw [max_eq_left (sub_nonneg.mpr h)] at he'
  have hb := mul_le_mul_of_nonneg_right (show n-t ≤ u by linarith only [hn',he])
    (add_nonneg (sub_nonneg.mpr hq) hz'.le)
  linarith only [hb,he',hε'',hε,congrArg (u*·) hz]

variable (hl : (l:ℝ)+(q g-t g)<t g) (ht : Tail g 0 l)

include a hl
lemma near_edge : edge g < σ l :=
  unitInterval.symm_lt_symm.mpr (show (l:ℝ)<t g by
    linarith only [hl,show t g≤q g from a.term.sel.orient])

include c
omit hl in
lemma coverage (hr : edge g < σ l) (d : Tail g 0 l) {ε : ℝ} (hε : 0<ε) :
    ∃ w v:I, w<σ l ∧ v<σ l ∧ (σ l:ℝ)-w<ε ∧ ∀ᵐ i:I, lowerCut g < i → v < i → i<σ l →
      ∀ᵐ x:I, lowerCut g<x → x<w → 1-q g-ε ≤ N h x i := by
  have hh : q g < (σ l:ℝ) := (left_core a.term.sel).trans hr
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
    (Bool.le_iff_imp.mp (a.flat.alt le_rfl hxw.le le_rfl) (hv' _ hiv hil))
  linarith only [h,hx']

include b ht
theorem witness (hj : lowerCut g<j) (hh : Hit g l j) (hy : y<σ l) (hj' : j<w) (hw : w≤σ l)
    {P : Pair → Prop} (hp : ∀ᵐ v:Pair, P v) :
    ∃ i j₀:I, edge g < i ∧ y < i ∧ i<σ l ∧ j<j₀ ∧ j₀<w ∧
      P (i,j₀) ∧ Cell g h l i j₀ ∧ D h i j₀<t g-slack g l ∧
      ∀ x:I, lowerCut g<x → g (x,i,j₀)=true := by
  obtain ⟨x,hx,hx',ha⟩ := hh
  have he := near_edge a hl
  have hu := upos a.term.sel
  have hz := slack_pos hl
  let ε := min (u g*(1-(l:ℝ)-x)) (u g*slack g l) / 4
  have hε : 0<ε := div_pos (lt_min (mul_pos hu (sub_pos.mpr hx')) (mul_pos hu hz)) (by norm_num)
  obtain ⟨u₀,v,hu₀,hv,he',hh⟩ := coverage a c he ht hε
  obtain ⟨i,hi,hi',he₀,he₁⟩ := choose_rank
    (max_lt he (max_lt hy hv)) ((ae_fwd ((cells a b c).and hp)).and hh)
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨hi₂,hi₃⟩ := max_lt_iff.mp hi₁
  obtain ⟨k,hk,hk',hk₀,hk₁⟩ := choose_rank hj' he₀
  have hq := (left_core a.term.sel).trans hi₀
  have ce := hk₀ hi₀ hi' (hj.trans hk) (hk'.trans_le hw)
  have hc := he₁ hq hi₃ hi'
  have hn : 1-(x:ℝ) ≤ N h i k := by
    rw [← length]
    refine len_ae (show Ioi x ≤ᵐ[volume] inc h i k from ?_)
    filter_upwards [ce.same,ce.free,volume.ae_ne (σ l)] with z hz hz' hu hx₀
    rcases lt_or_gt_of_ne hu with h|h
    · exact (hz h).trans (Bool.le_iff_imp.mp
        (a.flat.alt (le_of_lt (show x<z from hx₀)) le_rfl hk.le) (ha _ hq hi'))
    exact hz' h
  have he₂ := ce.fill u₀ hu₀.le ε hε.le hc
  have hd : D h i k<t g-slack g l := by
    refine flat_margin (u:=u g) rfl rfl hu a.term.sel.orient hz hn ce.high ?_ hε ?_ ?_ he' he₂
    · linarith only [ce.high,l.2.1,show 0≤q g from (lowerCut _).2.1]
    · unfold ε
      linarith only [min_le_left (u g*(1-(l:ℝ)-x)) (u g*slack g l)]
    · unfold ε
      linarith only [min_le_right (u g*(1-(l:ℝ)-x)) (u g*slack g l)]
  refine ⟨i,k,hi₀,hi₂,hi',hk,hk',hk₁,ce,hd,?_⟩
  intro z hz'
  obtain ⟨y,hy,hy',hs,hf⟩ := choose_rank (lt_min hz' (hq.trans hi'))
    (ce.same.and (ce.force (hd.trans (sub_lt_self _ hz))))
  obtain ⟨hy₀,hy₁⟩ := lt_min_iff.mp hy'
  exact Bool.le_iff_imp.mp (a.flat.alt hy₀.le le_rfl le_rfl) ((hs hy₁).symm.trans (hf hy))

#print axioms witness

end Colouring.Continuum.OneFlat
