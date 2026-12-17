module

public import StrictEqual
public import TreeForced

@[expose] public section


/-! E03. Vanishing low areas force the original rule itself to have
the binary form almost everywhere, including the mixed triples. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f : Rule}

lemma zero_area_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hz : area f = 0) :
    ∀ᵐ i, i < lowerCut f → wL f i = 1-q f ∧ upperTrace f i = lowerCut f := by
  have n : ∀ᵐ i ∂volume.restrict (Iio (lowerCut f)), 0 ≤ width f i := by
    rw [ae_restrict_iff' measurableSet_Iio]
    filter_upwards [width_range hf ha h] with i hi
    exact fun l => (hi l).1
  have z := (integral_eq_zero_iff_of_nonneg_ae n (width_int hf ha).integrableOn).mp hz
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio] at z
  filter_upwards [z,width_trace hf ha h] with i hi hi'
  intro l
  have e : width f i = 0 := hi l
  refine ⟨(sub_eq_zero.mp e).symm,Subtype.ext ?_⟩
  exact sub_eq_zero.mp ((hi' l).symm.trans e)

lemma left_bit (hf : Measurable f) (ha : Alternating f)
    {x i y : I} (hx : 0 < x) (hy : 1-(y:ℝ) < wL f i) : f (x,i,y) = true := by
  by_contra hn
  have hs : {z | (i,z) ∈ leftLow f} ⊆ Ioi y :=
    fun z hz => lt_of_not_ge (fun e => hn (Bool.le_iff_imp.mp (ha le_rfl le_rfl e) (hz.2 x hx)))
  have hc : MeasurableSet {z | (i,z) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  have he := measureReal_mono (μ:=volume) hs
  rw [measureReal_def volume (Ioi y),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2),← integral_indicator_one hc] at he
  exact hy.not_ge he

theorem Selected.forced_binary (h : Selected f) (ht : t f = q f)
    (hz : area f = 0) (hz' : area (flipOuter f) = 0) :
    ∀ᵐ p : T, BinaryAt f (lowerCut f) p := by
  let c := lowerCut f
  have hh : lowerCut (flipOuter f) = c := Subtype.ext ht
  have hl := zero_area_trace h.meas h.alt h.min hz
  have hr := zero_area_trace (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) hz'
  rw [show q (flipOuter f) = q f from ht,hh] at hr
  have good : ∀ᵐ i : I, 0 < i ∧ i < 1 ∧ i ≠ c ∧
      (i < c → wL f i = 1-q f ∧ upperTrace f i = c) ∧
      (i < c → wL (flipOuter f) i = 1-q f ∧ upperTrace (flipOuter f) i = c) := by
    filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I),volume.ae_ne c,hl,hr]
      with i hi hj hk l r
    exact ⟨lt_of_le_of_ne i.2.1 hi.symm,lt_of_le_of_ne i.2.2 hj,hk,l,r⟩
  have hx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have hi : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have hy : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have hp : MeasurePreserving (fun p : T => (p.1,p.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [hx.quasiMeasurePreserving.ae good,hi.quasiMeasurePreserving.ae good,
    hy.quasiMeasurePreserving.ae good,hp.quasiMeasurePreserving.ae
      (low_sign h.meas h.alt h.response)] with p gx gi gy hs
  rcases p with ⟨x,i,y⟩
  obtain ⟨px,tx,nx,lx,rx⟩ := gx
  obtain ⟨pi,_,ni,li,ri⟩ := gi
  obtain ⟨py,ty,ny,ly,ry⟩ := gy
  change f (x,i,y) = true ↔ (c ≤ x ∧ c ≤ i ∧ c ≤ y ∧ f (x,i,y) = true) ∨
    (i < c ∧ (c ≤ x ∨ c ≤ y))
  constructor
  · intro hb
    rcases lt_or_ge i c with k|k
    · refine Or.inr ⟨k,or_iff_not_imp_left.mpr ?_⟩
      intro hx'
      by_contra! hy'
      have e : wL f y + wL (flipOuter f) x < 1 := hs.mp (threshold_pos h.alt pi hb)
      rw [(ly hy').1,(rx (not_le.mp hx')).1] at e
      linarith only [e,(h.equal_range ht).2.1]
    have m := lt_of_le_of_ne k ni.symm
    refine Or.inl ⟨?_,k,?_,hb⟩
    · by_contra! he
      exact m.not_ge ((threshold_of_bit h.alt hb).trans
        ((threshold_le_upperTrace f x ty).trans_eq (lx he).2))
    · by_contra! he
      exact m.not_ge ((threshold_of_bit (flipOuter_alt h.alt)
        (show flipOuter f (y,i,x) = true from hb)).trans
        ((threshold_le_upperTrace _ _ tx).trans_eq (ry he).2))
  · rintro (⟨_,_,_,hb⟩|⟨k,l|r⟩)
    · exact hb
    · apply left_bit (flipOuter_meas h.meas) (flipOuter_alt h.alt) (i:=i) (y:=x) py
      rw [(ri k).1]
      exact sub_lt_sub_left (show q f < (x:ℝ) from (show c < x from lt_of_le_of_ne l nx.symm)) _
    · apply left_bit h.meas h.alt px
      rw [(li k).1]
      exact sub_lt_sub_left (show q f < (y:ℝ) from (show c < y from lt_of_le_of_ne r ny.symm)) _

#print axioms Selected.forced_binary
end Colouring.Continuum
