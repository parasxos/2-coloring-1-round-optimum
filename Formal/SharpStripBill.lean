module

public import SharpStripPair

@[expose] public section


/-! A07. Passing to the inner face in the actual optimizer gives
two upper bounds on a charged K entry. The second applies as soon
as that column of K is too short to sustain an intermediate action. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

lemma child_gap (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    lowerCut g < σ l ∧ 1-q g < (σ l:ℝ) := by
  have hh : (l:ℝ) ≤ t g := b.flat.trans a.firstLow_term.leR
  have hu := upos a.term.sel
  have ho : t g < q g := by rw [a.t_eq,a.q_eq]; exact a.active.proj.less
  unfold u at hu
  rw [unitInterval.coe_symm_eq]
  exact ⟨show q g < 1-(l:ℝ) by linarith only [hu,hh],by linarith only [ho,hh]⟩

abbrev rows (g : Rule) (l : I) := volume.real (fullRows (lowerCut g) (σ l) (centralTrace g l))
abbrev cols (g : Rule) (l : I) := volume.real (fullCols (lowerCut g) (σ l) (centralTrace g l))
abbrev kLength (g : Rule) (l y : I) := col (lowerCut g) (σ l) (outgoingTrace g l) y

lemma k_bill (b : Prefix f g h l p) (a : Endpoint f g e X s m) :
    ∀ᵐ y:I, y ∈ Ioo (lowerCut g) (σ l) → ∀ᵐ z:I, z ∈ Ioo (lowerCut g) (σ l) →
      outDeg g (z,y) ≤ l →
      cols g l ≤ u g+exc g z ∧
        (kLength g l y < 1-2*q g → cols g l ≤ 1-2*q g+exc g z) := by
  have he := b.outgoing_bound a
  have hp := b.price a
  have hw := left_pair (b.idle.and (weak_bit b.meas b.opt))
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  have hh := mp.quasiMeasurePreserving.ae (hp.and hw)
  rw [Measure.volume_eq_prod] at he hh
  filter_upwards [Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hh] with y hy hy' hyj
  filter_upwards [hy'] with z hz hzj hK
  have hn : N h z y ≤ 1-q g+exc g z := hz.1 (hyj.2.trans_le (σ l).2.2)
  obtain ⟨v,hv,ht,h₀⟩ := sample (child_gap a b).1 (hy.and hz.2)
  have hc := out_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht y
  have hl := row_floor a.flat.meas a.flat.alt hyj
  have cost (n : ℕ) : 1 ≤ N h z y + D h y (v n) := by
    have hr : h (z,y,v n) = g (z,y,v n) :=
      (h₀ n).2.1 (Or.inl fun he => he.2.2.elim hzj.2.not_gt
        (fun h => h.elim hyj.2.not_gt (hv n).2.not_gt))
    exact (h₀ n).2.2.2 (fun h' => cut_high a.flat.alt hK (hv n).2 (hr.symm.trans h'))
  constructor
  · apply hl.trans
    refine le_of_tendsto hc (Eventually.of_forall fun n => ?_)
    have hd := ((h₀ n).1 hyj (hv n)).1
    unfold u
    linarith only [cost n,hn,hd]
  intro hh
  have hm := in_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht y
  apply hl.trans
  apply le_of_tendsto hc
  filter_upwards [hm.eventually (gt_mem_nhds hh),
    ht.eventually ((continuous_subtype_val.tendsto (σ l)).eventually
      (lt_mem_nhds (child_gap a b).2))] with n hh hv'
  have hd := ((h₀ n).1 hyj (hv n)).2 hv' hh
  linarith only [cost n,hn,hd]

#print axioms k_bill
end Colouring.Continuum.Strip
