module

public import TreeStripPrice

@[expose] public section


/-! A09. The terminal representative already has a pure first block
of width b. The plateau test and both outer traces give its decisions. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

def Blocks.single (m : I) : Blocks where
  lo _ := m
  hi _ := 1

lemma Uniform.single (m : I) : Uniform (Blocks.single m) (σ m) (1-(m:ℝ)) := by
  refine ⟨?_,?_,1,?_,?_⟩
  · filter_upwards [volume.ae_ne (1:I)] with i hi hx
    exact ⟨le_of_eq (unitInterval.symm_symm m),show m < i from by simpa using hx,
      lt_of_le_of_ne i.2.2 hi,rfl⟩
  · filter_upwards with i _
    filter_upwards with j _ _
    exact ⟨rfl,rfl⟩
  · change (1:ℝ) = 1-(1-(m:ℝ))+(1-(m:ℝ))
    ring
  filter_upwards with i _ _
  exact ⟨by simp [Blocks.single],rfl⟩

namespace Base
variable (a : Endpoint f g e X s m)
include a

lemma q_lt : lowerCut g < m := by
  have he : (m:ℝ) = upperCut (flipOuter f) := congrArg Subtype.val a.top
  have hb := a.low
  unfold bCut at hb
  have hg := upos a.active.sel
  unfold u at hg
  change q g < (m:ℝ)
  rw [a.q_eq]
  linarith only [he,hb,hg]

lemma dual : ∀ᵐ z, lowerCut (flipOuter g) < z →
    m ≤ upperTrace (flipOuter g) z ∧ (z < m → upperTrace (flipOuter g) z = m) := by
  have he : (m:ℝ) = upperCut (flipOuter f) := congrArg Subtype.val a.top
  filter_upwards [a.dual,a.active.lowCap] with z hz hv ht
  rw [hz]
  rw [a.right] at ht
  have h₀ : m ≤ upperTrace (flipOuter f) z :=
    he.trans_le ((upper_le_plateau _).trans
      (trace_lower_plateau a.common.flip.meas a.common.flip.alt a.common.flip.opt ht))
  exact ⟨h₀,fun h => le_antisymm (hv (lt_of_lt_of_eq h he)) h₀⟩

lemma high : ∀ᵐ v : T, lowerCut g < v.1 → m < v.2.2 → g v = true := by
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [a.term.bitR,mp.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with v hv hn hx hz
  have hu : upperCut g < (v.1:ℝ) := by rw [a.upper,a.pin,← a.q_eq]; exact hx
  rw [hv hz,upper_after_cut a.flat.alt hu]
  exact lt_of_le_of_ne v.2.1.2.2 hn

lemma low : ∀ᵐ v : T, lowerCut (flipOuter g) < v.2.2 → v.2.2 < m →
    (m < v.1 ∨ m < v.2.1) → (g v = true ↔ v.2.1 < m) := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [a.term.bitL,mp.quasiMeasurePreserving.ae (dual a),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with v hv h₁ hn hz hz' ht
  have hh := (h₁ hz).2 hz'
  rcases ht with hx|hi
  · rw [hv hx,hh]
  refine iff_of_false ?_ hi.not_gt
  intro hb
  exact hi.not_ge (((threshold_of_bit a.flat.flip.alt
    (show flipOuter g (v.2.2,v.2.1,v.1) = true from hb)).trans
    (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.1.2.2 hn))).trans_eq hh)

lemma initial : Prefix f g g (bRank f) (Blocks.single m) := by
  have he : bRank f = σ m := by
    apply Subtype.ext
    rw [a.top]
    rfl
  have hb : bCut f = 1-(m:ℝ) := congrArg Subtype.val he
  have hs : SpikeReset f g g := ⟨a.flat.meas,
    fun u hu => a.flat.opt.1 u hu.nullMeasurable,
    Eventually.of_forall fun _ _ _ _ => rfl,Eventually.of_forall fun _ _ _ _ => rfl,
    Eventually.of_forall fun _ _ _ => rfl⟩
  have hq := q_lt a
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  refine ⟨hs,by rw [he,hb]; exact Uniform.single _,le_rfl,a.b_first,?_,?_,?_,
    Eventually.of_forall fun _ _ => rfl⟩
  · rw [he,unitInterval.symm_symm]
    filter_upwards [low a,high a,mp.quasiMeasurePreserving.ae (volume.ae_ne m),
      mr.quasiMeasurePreserving.ae (volume.ae_ne m),
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
      with v hl hu hn hn' hon hx _ hz ht
    rcases lt_or_gt_of_ne hn with hj|hj
    · have h₁ := hl ((Layer.order a).trans hz) hj (ht.imp_right (fun hs => hs.resolve_right hj.not_gt))
      rw [ne_eq,h₁,not_lt]
      exact ⟨fun h => ⟨lt_of_le_of_ne h hn'.symm,lt_of_le_of_ne v.1.2.2 hon,hj⟩,fun h => h.1.le⟩
    exact iff_of_false (not_not.mpr (hu hx hj)) (fun h => hj.not_gt h.2.2)
  · rw [he,unitInterval.symm_symm]
    filter_upwards [low a] with v hv _ _ hz hz' ht
    rw [hv hz (hz'.trans hq) ht]
    exact ⟨fun hi => ⟨ht.resolve_right hi.not_gt,hi⟩,fun h => h.2⟩
  rw [he,unitInterval.symm_symm]
  filter_upwards [a.term.bitL,mp.quasiMeasurePreserving.ae (dual a)] with v hv hd hx _ hi hz
  exact (hv hx).mpr ((hi.trans hq).trans_le (hd hz).1)

#print axioms initial
end Base
end Colouring.Continuum.Strip
