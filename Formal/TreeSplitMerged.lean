module

public import TreeSplitRejoin

@[expose] public section


/-! A09. The merged rule has all the local identities of one block.
Consequently the original cut between the two optimal strips was at
the midpoint. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

namespace Joint
variable (j : Joint g k r m d)
include j

lemma merged_left :
    ∀ᵐ v : T, lowerCut g < v.1 → v.2.1 ∈ Ioo (lowerCut g) r → v.2.2 ∈ Ioo d r →
      rejoin g k r m d v = true := by
  filter_upwards [j.center] with v hc hx hy hz
  by_cases h₁ : v.2.1 ∈ Ioo m r ∧ v.2.2 ∈ Ioo d m
  · exact (in_change h₁.1 h₁.2).mpr hx
  by_cases h₂ : v.1 ∈ Ioo m r ∧ v.2.1 ∈ Ioo d m
  · exact (out_change h₂.1 h₂.2).mpr hz.1
  rw [no_change h₁ h₂]
  by_contra hb
  rcases (hc hx hy (j.gap.trans hz.1) (.inr (.inr hz.1))).mp hb with hh|hh
  · exact h₁ ⟨⟨hh.1,hy.2⟩,hz.1,hh.2.2⟩
  exact hz.1.not_gt hh.2.2.2

lemma merged_right :
    ∀ᵐ v : T, v.1 ∈ Ioo d r → v.2.1 ∈ Ioo (lowerCut (flipOuter g)) d →
      lowerCut (flipOuter g) < v.2.2 → rejoin g k r m d v = true := by
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [j.center,j.wing,j.cross,mp.quasiMeasurePreserving.ae
    (volume.ae_ne (lowerCut g)),mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with v hc hw he hn hm hx hy hz
  rw [no_change (fun h => (hy.2.trans j.lower).not_gt h.1.1) (fun h => hy.2.not_gt h.2.1)]
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact he hx.1 ⟨hy.1,hl⟩ hz
  have hi : v.2.1 ∈ Ioo (lowerCut g) r := ⟨hl,(hy.2.trans j.lower).trans j.upper⟩
  rcases lt_or_gt_of_ne hm with h|h
  · exact (hw hx hi hz h).mpr (.inr hy.2)
  by_contra hb
  exact ((hc (j.gap.trans hx.1) hi h (.inl hx.1)).mp hb).elim
    (fun h' => (hy.2.trans j.lower).not_gt h'.1) (fun h' => hy.2.not_gt h'.1)

lemma merged_full :
    ∀ᵐ v : T, v.1 ∈ Ioo d r → v.2.1 ∈ Ioo d r →
      (rejoin g k r m d v = true ↔ d < v.2.2) := by
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [j.center,j.wing,j.last,mp.quasiMeasurePreserving.ae
    (volume.ae_ne m),measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne m),
    mr.quasiMeasurePreserving.ae (volume.ae_ne d),mr.quasiMeasurePreserving.ae
    (volume.ae_ne (lowerCut g)),mr.quasiMeasurePreserving.ae
    (volume.ae_ne (lowerCut (flipOuter g)))] with v hc hw he hn hm ht hu hs hx hy
  by_cases h₁ : v.2.1 ∈ Ioo m r ∧ v.2.2 ∈ Ioo d m
  · exact iff_of_true ((in_change h₁.1 h₁.2).mpr (j.gap.trans hx.1)) h₁.2.1
  by_cases h₂ : v.1 ∈ Ioo m r ∧ v.2.1 ∈ Ioo d m
  · exact out_change h₂.1 h₂.2
  rw [no_change h₁ h₂]
  have hi : v.2.1 ∈ Ioo (lowerCut g) r := ⟨j.gap.trans hy.1,hy.2⟩
  rcases lt_or_gt_of_ne ht with hz|hz
  · refine iff_of_false ?_ hz.not_gt
    rcases lt_or_gt_of_ne hu with hl'|hl'
    · rcases lt_or_gt_of_ne hs with h|h
      · exact he hi.1 h
      rw [hw hx hi h hl']
      exact fun he' => h₂ ⟨⟨(he'.resolve_right hy.1.not_gt).1,hx.2⟩,hy.1,
        (he'.resolve_right hy.1.not_gt).2⟩
    refine (hc (j.gap.trans hx.1) hi hl' (.inl hx.1)).mpr ?_
    rcases lt_or_gt_of_ne hn with h|h
    · exact .inr ⟨hy.1,h,lt_of_le_of_ne (le_of_not_gt fun h' => h₂ ⟨⟨h',hx.2⟩,hy.1,h⟩) hm,hz⟩
    exact .inl ⟨h,hx.2,hz.trans j.lower⟩
  refine iff_of_true ?_ hz
  by_contra hb
  rcases (hc (j.gap.trans hx.1) hi (j.gap.trans hz) (.inl hx.1)).mp hb with h'|h'
  · exact h₁ ⟨⟨h'.1,hy.2⟩,hz,h'.2.2⟩
  exact hz.not_gt h'.2.2.2

lemma merged_idle :
    ∀ᵐ v : T, v.1 < lowerCut g ∨ v.2.2 < lowerCut (flipOuter g) →
      rejoin g k r m d v = g v := by
  filter_upwards [j.idle,j.first,j.last] with v he hp hl hv
  rw [← he hv]
  by_cases h₁ : v.2.1 ∈ Ioo m r ∧ v.2.2 ∈ Ioo d m
  · have hx := hv.resolve_right ((j.less.trans j.gap).trans h₁.2.1).not_gt
    apply Bool.eq_iff_iff.mpr
    rw [in_change h₁.1 h₁.2]
    exact iff_of_false hx.not_gt (hp hx (j.lower.trans h₁.1.1))
  by_cases h₂ : v.1 ∈ Ioo m r ∧ v.2.1 ∈ Ioo d m
  · have hz := hv.resolve_left ((j.gap.trans j.lower).trans h₂.1.1).not_gt
    apply Bool.eq_iff_iff.mpr
    rw [out_change h₂.1 h₂.2]
    exact iff_of_false ((hz.trans j.less).trans j.gap).not_gt (hl (j.gap.trans h₂.2.1) hz)
  exact no_change h₁ h₂

theorem merged : Block g (rejoin g k r m d) r d :=
  ⟨rejoin_meas g r m d j.meas,j.merged_left,j.merged_right,j.merged_full,j.merged_idle⟩

theorem lengths {M : I} (a : Endpoint f g e X s M) (hd : σ (firstLow f) ≤ d) :
    (m:ℝ)-d = (r:ℝ)-m :=
  j.merged.equal a hd j.lower j.upper (optimal_ae j.meas
    ((Division.two j.lower j.upper).cut_meas _ j.merged.meas) j.opt j.restore)

#print axioms lengths
end Joint
end Colouring.Continuum.Strip.Split
