module

public import SharpStripBill

@[expose] public section


/-! A07 (6). The large-column branch limits the K-support directly
through its area. In the other branch we count full rows. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y : I} {p : Blocks}

private lemma mask_cost (hg : Measurable g) (l y : I) {S : Set I} (hs : MeasurableSet S)
    (hu : ∀ᵐ z:I, z ∈ Ioo (lowerCut g) (σ l) → outDeg g (z,y) ≤ l → z∈S) :
    kLength g l y ≤ volume.real S := by
  rw [← integral_indicator_one hs]
  apply le_trans _ (setIntegral_le_integral (s:=Ioo (lowerCut g) (σ l))
    ((integrable_const 1).indicator hs) (Eventually.of_forall fun x => (ind_box _ _).1))
  apply setIntegral_mono_on_ae
    ((outgoing_bd hg l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    ((integrable_const 1).indicator hs).integrableOn measurableSet_Ioo
  filter_upwards [hu] with z hz hz'
  by_cases hh : outDeg g (z,y) ≤ l
  · rw [indicator_of_mem (hz hz' hh)]
    simp [outgoingTrace,hh]
  rw [id_eq,outgoingTrace,indicator_of_notMem (show (z,y) ∉ {q| outDeg g q ≤ l} from hh)]
  exact (ind_box S z).1

lemma k_rows (hg : Measurable g) (ha : Alternating g) (hy : y < σ l) :
    kLength g l y ≤ rows g l :=
  mask_cost hg l y (fullRows_meas (central_bd hg l) _ _)
    (Eventually.of_forall fun _ hz h => out_support ha hz hy h)

private lemma k_large (a : Endpoint f g e X s m) {y : I}
    (hu : ∀ᵐ z:I, z ∈ Ioo (lowerCut g) (σ l) → outDeg g (z,y) ≤ l → 0.06 ≤ exc g z) :
    kLength g l y ≤ area f/0.06 := by
  have he : (∫ z in Ioo (lowerCut g) (σ l), outgoingTrace g l (z,y)*0.06) ≤
      ∫ z in Ioo (lowerCut g) (σ l), exc g z := by
    refine setIntegral_mono_on_ae
      (((outgoing_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int.mul_const 0.06).integrableOn
      (exc_int g).integrableOn measurableSet_Ioo ?_
    filter_upwards [hu] with z hz hz'
    by_cases hh : outDeg g (z,y) ≤ l
    · simpa [outgoingTrace,hh] using hz hz' hh
    simpa [outgoingTrace,hh] using (show 0 ≤ exc g z from measureReal_nonneg)
  rw [integral_mul_const] at he
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<0.06)).mpr (he.trans (price_total a l))

theorem tail (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hB : 0 < area (flipOuter f)) (hl : (l:ℝ)<0.303*t f)
    (hd : 0 < missing (lowerCut g) (σ l) (centralTrace g l))
    (hw : u g < cols g l) (hp : rows g l < u g-(q g-t g) ∨ u g+0.06 < cols g l) :
    Tail g (rm f) l := by
  have c := a.flat
  have hfr := window a b hB hl
  have he : u g=u f := by rw [u,u,a.q_eq,a.t_eq]
  have htiny : area f/0.06 < u g-(q g-t g) := by
    have hh := area_price a
    rw [he,a.q_eq,a.t_eq]
    exact hfr.tiny (by rwa [← he])
  have hk : u g-(q g-t g) = 1-2*q g := by unfold u;ring
  refine ⟨?_,missing_hole c.meas c.alt (child_gap a b).1.le hd⟩
  filter_upwards [k_bill b a] with y hy hy₁ hy₂
  have hy' := hy ⟨hy₁,hy₂⟩
  have hK : kLength g l y < 1-2*q g := by
    rw [← hk]
    rcases hp with hp|hp
    · exact (k_rows c.meas c.alt hy₂).trans_lt hp
    apply lt_of_le_of_lt (k_large a ?_) htiny
    filter_upwards [hy'] with z hz hz' ho
    linarith only [hp,(hz hz' ho).1]
  filter_upwards [hy'] with z hz hz₁ hz₂
  have hzl : lowerCut g < z := show q g < (z:ℝ) from
    (le_add_of_nonneg_right (rm_nonneg a.active.sel)).trans_lt hz₁
  have hm : l < outDeg g (z,y) := by
    by_contra! h
    linarith only [price_small a hz₁,(hz ⟨hzl,hz₂⟩ h).2 hK,hw,hk]
  obtain ⟨w,hw,ht⟩ := cut_low hm
  exact ⟨w,hw,fun x hx _ => Bool.le_iff_imp.mp (c.alt le_rfl le_rfl hx.le) ht⟩

#print axioms tail
end Colouring.Continuum.Strip
