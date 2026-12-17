module

public import SharpLargeTests

@[expose] public section


/-! A12 §5. A positive nonfull column forces every prior rank whose
excess is smaller than the height. This yields the common area cap. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)
open OneFlat (Cell)

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

lemma exc_anti (g : Rule) : Antitone (exc g) :=
  fun _ _ h => measureReal_mono (fun _ hx => ⟨hx.1,h.trans_lt hx.2⟩)

lemma below_price (g : Rule) (d : ℝ) :
    ∀ᵐ x:I, exc g x < d → ∃ x₀:I, x₀ < x ∧ exc g x₀ < d := by
  let S := {x | exc g x < d}
  filter_upwards [volume.ae_ne (sInf S)] with x hx h
  by_contra! hh
  exact hx (le_antisymm (le_sInf fun y hy => le_of_not_gt fun h' => (hh y h').not_gt hy)
    (sInf_le (show x∈S from h)))

include a
lemma area_at (hx : lowerCut g < x) (hx' : x ≤ σ l) : ((x:ℝ)-q g)*exc g x ≤ area f := by
  have he : (∫ _ in Ioo (lowerCut g) x, exc g x) ≤ ∫ y in Ioo (lowerCut g) x, exc g y :=
    setIntegral_mono_on (integrable_const _) (exc_int g).integrableOn measurableSet_Ioo
      (fun _ h => exc_anti g h.2.le)
  rw [setIntegral_const,smul_eq_mul,massIoo hx.le] at he
  exact he.trans ((setIntegral_mono_set (exc_int g).integrableOn
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (show Ioo (lowerCut g) x ≤ᵐ[volume] J g l from Eventually.of_forall fun _ h => ⟨h.1,h.2.trans_le hx'⟩)).trans (price_total a l))

include c
lemma force_rank : ∀ᵐ v:Pair, v.1 < σ l → ∀ᵐ x:I, x < σ l →
    ∀ d:ℝ, Hessian.D h v.1 v.2 ≤ q g-d → exc g x < d →
    h (x,v.1,v.2)=true := by
  filter_upwards [c.force,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (c.price a))]
    with v hv hp hi
  filter_upwards [hv,hp] with x hx hx' _ d hd he
  apply hx.1
  linarith only [hx' (hi.trans_le (σ l).2.2),hd,he]

include b d
lemma first_fill (hx : x₀ < x) (hx' : x < σ l) (he : exc g x₀ < height g l)
    (hy : y < σ l) (hj : lowerCut g < j) (hh : Hit g l j)
    (hz : j<z) (hz' : z≤σ l) : g (x,y,z)=true := by
  have hu := upos a.term.sel
  have hv : 0 < Strip.L g l/u g := div_pos (by rw [height_id]; exact add_pos hu d.ht) hu
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hu (div_pos (sub_pos.mpr he) hv))
  obtain ⟨hεu,hεv⟩ := lt_min_iff.mp hε'
  have ht := (lt_div_iff₀ hv).mp hεv
  obtain ⟨i,k,_,hi,hi',_,hk,hp,ce,hd⟩ :=
    hit_test a b c d hε hεu hj hh hy hz hz' (force_rank a c)
  obtain ⟨w,hw,hw',hf,hs⟩ := choose_rank hx ((hp hi').and ce.same)
  have he' : exc g w < height g l-Strip.L g l/u g*ε := by
    linarith only [exc_anti g hw.le,ht]
  have hw₁ := hw'.trans hx'
  have hh : h (w,i,k)=true := hf hw₁ _ (by linarith only [hd]) he'
  exact Bool.le_iff_imp.mp (a.flat.alt hw'.le hi.le hk.le) ((hs hw₁).symm.trans hh)

include hr
lemma safe_low (hx : x₀ < x) (hx' : x < σ l) (he : exc g x₀ < height g l)
    (hy : y < σ l) (hz : z∈Y l r) : g (x,y,z)=true := by
  obtain ⟨j,hj,hj'⟩ := exists_between hz.1
  exact first_fill a b c d hx hx' he hy ((d.short_cut a hr).trans hj)
    (d.not_full a hr ⟨hj,hj'.trans hz.2⟩) hj' hz.2.le

lemma safe_ae : ∀ᵐ x:I, x∈J g l → exc g x < height g l →
    ∀ y z:I, y < σ l → z∈Y l r → g (x,y,z)=true := by
  filter_upwards [below_price g (height g l)] with x hx h₁ h₂ y z hy hz
  obtain ⟨x₀,hx₀,he⟩ := hx h₂
  exact safe_low a b c d hr hx₀ h₁.2 he hy hz

lemma safe_point (hx : q g+c₀ f g l < (x:ℝ)) (hx' : x < σ l)
    (hy : y < σ l) (hz : z ∈ Y l r) : g (x,y,z)=true := by
  have hn : 0 ≤ c₀ f g l := div_nonneg (a.active.proj.budgets a.active.sel).Ap d.ht.le
  obtain ⟨v,hv,hv'⟩ := exists_between hx
  have hh : q g < v := (le_add_of_nonneg_right hn).trans_lt hv
  let w : I := ⟨v,(lowerCut g).2.1.trans hh.le,hv'.le.trans x.2.2⟩
  have hw : w<x := hv'
  have h₀ : c₀ f g l < (w:ℝ)-q g := by change _ < v-q g; linarith only [hv]
  have he : exc g w < height g l := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hh.le)
    have h₁ := (div_lt_iff₀ d.ht).mp h₀
    exact (area_at a (show lowerCut g < w from hh) (hw.trans hx').le).trans_lt h₁
  exact safe_low a b c d hr hw hx' he hy hz

lemma coverage : ∀ᵐ i:I, i ∈ Y l r → Covered g h l i (c₀ f g l) := by
  have hn : 0 ≤ c₀ f g l := div_nonneg (a.active.proj.budgets a.active.sel).Ap d.ht.le
  have hh : q g+c₀ f g l < (σ l:ℝ) := by
    have hu := d.cost
    have hv : 0 ≤ gap g := sub_nonneg.mpr a.term.sel.orient
    have hv' := height_id g l
    unfold Strip.L at hv'
    linarith only [hu,hv,hv',d.ht]
  filter_upwards [ae_rev (OneFlat.cover a c)] with i hi hiY
  filter_upwards [hi] with x hx hxq hxw
  by_contra! e
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hh
    (show q g+c₀ f g l < 1-N h x i by linarith only [e]))
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv'
  let z:I := ⟨v,(lowerCut g).2.1.trans ((le_add_of_nonneg_right hn).trans hv.le),
    hv₁.le.trans (σ l).2.2⟩
  have he : g (z,x,i)=true := safe_point a b c d hr hv hv₁ hxw hiY
  have hu : 1-v ≤ N h x i := hx hxq hxw (d.inside a hr hiY).1 hiY.2 z he
  linarith only [hu,hv₂]

#print axioms coverage
#print axioms safe_ae
end Colouring.Continuum.Large
