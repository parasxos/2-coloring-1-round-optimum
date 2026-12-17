module

public import StrictCrossFlat

@[expose] public section


/-! R07. A gap from the first price q survives without a lower bound on the height t−l. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

def halfDist (g : Rule) (l : I) := (t g-l)/2

lemma halfDist_pos (hl : (l:ℝ)<t g) : 0<halfDist g l := by
  unfold halfDist
  linarith

lemma new_halfDist {n d t q l x ε w z u : ℝ} (he : u=1-q-t) (hz : z=(t-l)/2)
    (hu : 0<u) (hz' : 0<z) (hn : 1-x≤n) (hn' : n≤1-q)
    (hn₀ : n-l≤1) (hε : 0<ε) (hε' : 4*ε≤u*(1-l-x)) (hε'' : 4*ε≤u*z)
    (hw : w<ε) (hf : (u-ε)*(n-l) ≤ max (n-t) 0*(1-t-d)+w) : d<q-z := by
  by_contra! h
  have hc := mul_le_mul_of_nonneg_left hn₀ hε.le
  have hm := mul_le_mul_of_nonneg_left (show 1-t-d≤u+z by linarith only [h,he])
    (le_max_right (n-t) 0)
  have he' : u*(n-l) < max (n-t) 0*(u+z)+2*ε := by
    linarith only [hc,hw,hf,hm]
  rcases le_total n t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul] at he'
    linarith only [he',hε',hε,mul_le_mul_of_nonneg_left hn hu.le]
  rw [max_eq_left (sub_nonneg.mpr h)] at he'
  have hb := mul_le_mul_of_nonneg_right (show n-t ≤ u by linarith only [hn',he])
    hz'.le
  linarith only [hb,he',hε'',hε,congrArg (u*·) hz]

variable (hl : (l:ℝ)<t g) (ht : Tail g 0 l)

variable (ha : area f=0)
include a b c ha hl ht
theorem witness (hj : lowerCut g<j) (hh : Hit g l j) (hy : y<σ l) (hj' : j<w) (hw : w≤σ l)
    {P : Pair → Prop} (hp : ∀ᵐ v:Pair, P v) :
    ∃ i j₀:I, edge g < i ∧ y < i ∧ i<σ l ∧ j<j₀ ∧ j₀<w ∧
      P (i,j₀) ∧ Cell g h l i j₀ ∧ D h i j₀<q g-halfDist g l ∧
      ∀ x:I, lowerCut g<x → g (x,i,j₀)=true := by
  obtain ⟨x,hx,hx',ha₀⟩ := hh
  have he : edge g < σ l := unitInterval.symm_lt_symm.mpr hl
  have hu := upos a.term.sel
  have hz := halfDist_pos hl
  let ε := min (u g*(1-(l:ℝ)-x)) (u g*halfDist g l) / 4
  have hε : 0<ε := div_pos (lt_min (mul_pos hu (sub_pos.mpr hx')) (mul_pos hu hz)) (by norm_num)
  obtain ⟨u₀,v,hu₀,hv,he',hh⟩ := coverage a c he ht hε
  obtain ⟨i,hi,hi',he₀,he₁⟩ := choose_rank
    (max_lt he (max_lt hy hv)) ((ae_fwd ((cells a b c).and (hp.and (force a c ha)))).and hh)
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨hi₂,hi₃⟩ := max_lt_iff.mp hi₁
  obtain ⟨k,hk,hk',hk₀,hk₁,hf₀⟩ := choose_rank hj' he₀
  have hq := (left_core a.term.sel).trans hi₀
  have ce := hk₀ hi₀ hi' (hj.trans hk) (hk'.trans_le hw)
  have hc := he₁ hq hi₃ hi'
  have hn : 1-(x:ℝ) ≤ N h i k := by
    rw [← length]
    refine len_ae (show Ioi x ≤ᵐ[volume] inc h i k from ?_)
    filter_upwards [ce.same,ce.free,volume.ae_ne (σ l)] with z hz hz' hu hx₀
    rcases lt_or_gt_of_ne hu with h|h
    · exact (hz h).trans (Bool.le_iff_imp.mp
        (a.flat.alt (le_of_lt (show x<z from hx₀)) le_rfl hk.le) (ha₀ _ hq hi'))
    exact hz' h
  have he₂ := ce.fill u₀ hu₀.le ε hε.le hc
  have hd : D h i k<q g-halfDist g l := by
    refine new_halfDist (u:=u g) rfl rfl hu hz hn ce.high ?_ hε ?_ ?_ he' he₂
    · linarith only [ce.high,l.2.1,show 0≤q g from (lowerCut _).2.1]
    · unfold ε
      linarith only [min_le_left (u g*(1-(l:ℝ)-x)) (u g*halfDist g l)]
    · unfold ε
      linarith only [min_le_right (u g*(1-(l:ℝ)-x)) (u g*halfDist g l)]
  refine ⟨i,k,hi₀,hi₂,hi',hk,hk',hk₁,ce,hd,?_⟩
  intro z hz'
  obtain ⟨y,hy,hy',hs,hf⟩ := choose_rank (lt_min hz' (hq.trans hi'))
    (ce.same.and (hf₀ (hd.trans (sub_lt_self _ hz))))
  obtain ⟨hy₀,hy₁⟩ := lt_min_iff.mp hy'
  exact Bool.le_iff_imp.mp (a.flat.alt hy₀.le le_rfl le_rfl) ((hs hy₁).symm.trans (hf hy))


#print axioms witness

end Colouring.Continuum.CrossStrip
