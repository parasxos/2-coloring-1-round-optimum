module

public import TreeLargeBlocks

@[expose] public section


/-! A13. Reusing the ordered merge comparison on the final two
actual blocks of a prefix. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau

variable {f g h : Rule} {e X s m l r d z : I} {p : Blocks}

theorem Prefix.two_blocks (b : Prefix f g h l p) (a : Endpoint f g e X s m)
    (hz : σ l < z) (hr : z < r)
    (hl : ∀ᵐ i, σ l < i → i < z → p.lo i = σ l ∧ p.hi i = z)
    (hu : ∀ᵐ i, z < i → i < r → p.lo i = z ∧ p.hi i = r) :
    Split.Joint g h r z (σ l) := by
  have hd := unitInterval.symm_le_symm.mpr b.flat
  have hq := Split.gap a hd
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  refine ⟨b.meas,b.opt,hr,hz,hq,Layer.order a,?_,?_,?_,?_,?_,?_⟩
  · exact b.idle.mono fun _ he h' => he (h'.imp_left fun hx hi => hx.not_gt hi.1)
  · exact (b.lower_pin a).mono fun _ he hx hi => he hx (hd.trans_lt hi)
  · exact (b.low_out a).mono fun _ he hi hh => he ((Layer.less_cut a).trans hi) hh
  · filter_upwards [b.cube,mp.quasiMeasurePreserving.ae (hl.and hu),
      mp.quasiMeasurePreserving.ae (volume.ae_ne z)] with v he hp hn hx hi hw ht
    rw [he hx hi.1 hw ht]
    rcases lt_or_gt_of_ne hn with hy|hy
    · by_cases hh : σ l < v.2.1
      · obtain ⟨h₁,h₂⟩ := hp.1 hh hy
        simp only [h₁,h₂,hy.not_gt,hy,false_and,false_or,true_and]
      simp only [hh,hy.not_gt,false_and,false_or]
    obtain ⟨h₁,h₂⟩ := hp.2 hy hi.2
    simp only [hy,hy.not_gt,hz.trans hy,h₁,h₂,false_and,or_false,true_and]
  · filter_upwards [b.wing,measurePreserving_fst.quasiMeasurePreserving.ae (hl.and hu),
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne z)] with v he hp hn hx hi hw hw'
    rw [he (hq.trans hx.1) hi.1 hw hw' (.inl hx.1)]
    rcases lt_or_gt_of_ne hn with hy|hy
    · simp only [hy.not_gt,(hp.1 hx.1 hy).1,hx.1,true_and,false_and,false_or]
    simp only [hy,(hp.2 hy hx.2).1,hx.1,true_and]
    exact ⟨Or.inl,fun h => h.elim id fun hy' => hy'.trans hz⟩
  filter_upwards [b.cross] with v he hx hi hw
  exact he hx hi.1 hi.2 hw

theorem Split.Joint.advantage (j : Split.Joint g h r z d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) : 0 ≤ Split.adjust g r d 1 := by
  have div := Split.Division.two j.lower j.upper
  have ho := Split.optimal_ae j.meas (div.cut_meas _ j.merged.meas) j.opt j.restore
  have he := sub_nonneg.mpr (Split.val_max (div.cut_meas _ j.merged.meas) ho j.merged.meas)
  rw [j.merged.ordinary a div hd] at he
  exact nonneg_of_mul_nonneg_right he (mul_pos (Split.pos j.upper) (Split.pos j.lower))

theorem Prefix.width_cases (b : Prefix f g h l p) (a : Endpoint f g e X s m) :
    (l:ℝ) = bCut f ∨ (2*bCut f ≤ (l:ℝ) ∧
      u f*(q f-t f-2*bCut f) ≤ area f-area (flipOuter f)) := by
  rcases (show bCut f ≤ (l:ℝ) from b.size).eq_or_lt with he|he
  · exact .inl he.symm
  obtain ⟨z,hz,hz'⟩ := b.blocks.last
  have hl : σ l < z := by
    change 1-(l:ℝ) < (z:ℝ)
    linarith only [hz,show 0 < bCut f from a.active.bpos]
  have hu : z < 1 := (show (z:ℝ) < 1 from by linarith only [hz,he])
  obtain ⟨r,hr,hr',hr''⟩ := b.blocks.preceding hl hu hz'
  have hd := unitInterval.symm_le_symm.mpr b.flat
  have hv := (b.two_blocks a hl hr hz' hr'').advantage a hd
  rw [Split.adjust_one a hd (hl.trans hr).le] at hv
  have hh : (r:ℝ)-(σ l:ℝ) = 2*bCut f := by
    change (r:ℝ)-(1-(l:ℝ)) = _
    linarith only [hz,hr']
  rw [hh] at hv
  exact .inr ⟨by linarith only [hz,hr',r.2.2],by linarith only [hv]⟩

#print axioms Prefix.width_cases
end Colouring.Continuum.Strip
