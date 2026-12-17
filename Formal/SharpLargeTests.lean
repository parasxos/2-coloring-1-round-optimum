module

public import SharpLargeZone

@[expose] public section


/-! A12 §5. Ordered test (10) on actual pairs, with a price error.
A zero first row gives uniform coverage near the upper endpoint. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)
open OneFlat (Cell)

variable {f g h : Rule} {e X s m l y z ξ i j r : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

def Covered (g h : Rule) (l i : I) (ε : ℝ) :=
  ∀ᵐ x:I, lowerCut g<x → x<σ l → 1-q g-ε ≤ N h x i

lemma margin_calc {u n q t l D ε : ℝ} (hu : 0 < u) (ht : l < t) (he : u=1-q-t)
    (hp : ε<u) (hn : l<n) (hn' : n ≤ 1-q)
    (hf : (u-ε)*(n-l) ≤ max (n-t) 0*(1-t-D)) :
    t < n ∧ D ≤ q-(t-l)+(u+(t-l))/u*ε := by
  have hc : t<n := by
    by_contra! h
    rw [max_eq_right (sub_nonpos.mpr h),zero_mul] at hf
    exact (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hn)).not_ge hf
  rw [max_eq_left (sub_nonneg.mpr hc.le)] at hf
  have hh : 0 ≤ q+ε-D := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hc)
    linarith only [hf,mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr ht.le),
      congrArg (·*(n-t)) he]
  have hw := mul_le_mul_of_nonneg_right (show n-t ≤ u by linarith) hh
  refine ⟨hc,?_⟩
  field_simp
  linarith only [hf,hw,congrArg (·*(n-t)) he]

lemma margin_test {ε : ℝ} (hu : 0 < u g) (ht : edge g < σ l)
    (hp : 0 ≤ ε) (hp' : ε<u g) (w : Cell g h l i j)
    (hc : Covered g h l i ε) (hn : (l:ℝ) < N h i j) :
    t g < N h i j ∧ Hessian.D h i j ≤ q g-height g l+Strip.L g l/u g*ε := by
  have he := w.fill (σ l) le_rfl ε hp hc
  rw [sub_self,add_zero] at he
  rw [height_id,show height g l = t g-l by change 1-(l:ℝ)-(1-t g)=_;ring]
  exact margin_calc hu (unitInterval.symm_lt_symm.mp ht) rfl hp' hn w.high he

include a c d
lemma near_cover {ε : ℝ} (hε : 0<ε) :
    ∃ v:I, v<σ l ∧ ∀ᵐ i:I, v < i → i<σ l → Covered g h l i ε := by
  have hh : q g < (σ l:ℝ) := (left_core a.term.sel).trans d.room
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hh (lt_add_of_pos_right (q g) hε))
  let x₀:I := ⟨x,(lowerCut g).2.1.trans hx.le,(lt_min_iff.mp hx').1.le.trans (σ l).2.2⟩
  have hx₀ : x₀ ∈ J g l := ⟨hx,(lt_min_iff.mp hx').1⟩
  have hs : ∃ v∈J g l, σ l ≤ threshold g (x₀,v) := by
    by_contra! h
    have hr : x₀ ∈ F g l := by
      refine ⟨hx₀,?_⟩
      have hu : row (lowerCut g) (σ l) (centralTrace g l) x₀ = ∫ _ in J g l, (1:ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo (fun z hz =>
          indicator_of_mem (show (x₀,z)∈{p | threshold g p < σ l} from h z hz) _)
      rw [hu,setIntegral_const,smul_eq_mul,mul_one,massIoo hh.le]
    have hm : (x₀:ℝ)-q g ≤ rows g l := row_location a.flat.meas a.flat.alt hr
    rw [d.zero] at hm
    exact hx.not_ge (sub_nonpos.mp hm)
  obtain ⟨v,hv,ht⟩ := hs
  refine ⟨v,hv.2,?_⟩
  filter_upwards [ae_rev (OneFlat.cover a c)] with i hi hi' hi''
  filter_upwards [hi] with y hy hy' hy''
  have he : g (x₀,y,i)=true :=
    Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hi'.le) (bit_of_lt a.flat.alt (hy''.trans_le ht))
  refine le_trans ?_ (hy hy' hy'' (hv.1.trans hi') hi'' x₀ he)
  change 1-q g-ε ≤ 1-x
  linarith only [(lt_min_iff.mp hx').2]

include b
theorem hit_test {ε : ℝ} (hε : 0<ε) (hε' : ε<u g) (hj : lowerCut g<j) (hh : Hit g l j)
    (hy : y<σ l) (hj' : j<z) (hz : z≤σ l) {P : Pair → Prop} (hp : ∀ᵐ v:Pair, P v) :
    ∃ i j₀:I, edge g < i ∧ y < i ∧ i<σ l ∧ j<j₀ ∧ j₀<z ∧
      P (i,j₀) ∧ Cell g h l i j₀ ∧ Hessian.D h i j₀ ≤ q g-height g l+Strip.L g l/u g*ε := by
  obtain ⟨x,hx,hx',ha⟩ := hh
  obtain ⟨v,hv,hv'⟩ := near_cover a c d hε
  obtain ⟨i,hi,hi',he₀,he₁⟩ := choose_rank
    (max_lt d.room (max_lt hy hv)) ((ae_fwd ((OneFlat.cells a b c).and hp)).and hv')
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨hi₂,hi₃⟩ := max_lt_iff.mp hi₁
  obtain ⟨k,hk,hk',hk₀,hk₁⟩ := choose_rank hj' he₀
  have hq := (left_core a.term.sel).trans hi₀
  have ce := hk₀ hi₀ hi' (hj.trans hk) (hk'.trans_le hz)
  have hn : 1-(x:ℝ) ≤ N h i k := by
    rw [← ResetData.length]
    refine len_ae (show Ioi x ≤ᵐ[volume] ResetData.inc h i k from ?_)
    filter_upwards [ce.same,ce.free,volume.ae_ne (σ l)] with z hz hz' hu hx₀
    rcases lt_or_gt_of_ne hu with h|h
    · exact (hz h).trans (Bool.le_iff_imp.mp
        (a.flat.alt (le_of_lt (show x<z from hx₀)) le_rfl hk.le) (ha _ hq hi'))
    exact hz' h
  have hn' : (l:ℝ) < N h i k := by
    linarith only [hn,show (x:ℝ)<1-(l:ℝ) from hx']
  exact ⟨i,k,hi₀,hi₂,hi',hk,hk',hk₁,ce,
    (margin_test (upos a.term.sel) d.room hε.le hε' ce (he₁ hi₃ hi') hn').2⟩

#print axioms hit_test
end Colouring.Continuum.Large
