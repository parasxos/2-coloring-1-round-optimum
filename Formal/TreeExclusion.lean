module

public import TreeForced
public import TreeBinary
public import Target

@[expose] public section


/-!
S06. Transport the high child of a forced split to an initial segment
by reflecting every rank, then apply unrestricted support to the
complemented high child. This excludes the endpoint of the price bracket.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

private def reflT (p : T) : T := (σ p.1,σ p.2.1,σ p.2.2)
private lemma reflT_mp : MeasurePreserving reflT volume volume :=
  unitInterval.measurePreserving_symm.prod
    (unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm)

lemma binary_as_jump {f : Rule} (hf : Measurable f) {q : I}
    (h : ∀ᵐ p : T, BinaryAt f q p) :
    ∃ g : Event, MeasurableSet g ∧ g ⊆ cube (σ q) ∧
      M (event f) = M (jump (σ q) 1 g) ∧ J (event f) = J (jump (σ q) 1 g) := by
  let G := reflT ⁻¹' event f
  let g := cube (σ q) ∩ G
  have hp := event_meas hf
  have hm : MeasurableSet G := hp.preimage reflT_mp.measurable
  refine ⟨g,(cube_meas _).inter hm,inter_subset_left,?_⟩
  have he : G =ᵐ[volume] jump (σ q) 1 g := by
    have hc : ∀ᵐ p : T, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
      have hh : ∀ᵐ i : I, 0 < i :=
        (volume.ae_ne (0:I)).mono fun x hx => lt_of_le_of_ne (show (0:I) ≤ x from x.2.1) hx.symm
      have hx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
      have hi : MeasurePreserving (fun p : T => p.2.1) volume volume :=
        measurePreserving_fst.comp measurePreserving_snd
      have hy : MeasurePreserving (fun p : T => p.2.2) volume volume :=
        measurePreserving_snd.comp measurePreserving_snd
      filter_upwards [hx.quasiMeasurePreserving.tendsto_ae.eventually hh,
        hi.quasiMeasurePreserving.tendsto_ae.eventually hh,
        hy.quasiMeasurePreserving.tendsto_ae.eventually hh] with p hx hi hy
      exact ⟨hx,hi,hy⟩
    filter_upwards [hc,reflT_mp.quasiMeasurePreserving.tendsto_ae.eventually h] with p hc h
    change p ∈ G ↔ p ∈ jump (σ q) 1 g
    have h1 : p.1 ≤ (1:I) := p.1.2.2
    have h2 : p.2.1 ≤ (1:I) := p.2.1.2.2
    have h3 : p.2.2 ≤ (1:I) := p.2.2.2.2
    simp only [BinaryAt,reflT,unitInterval.le_symm_comm,unitInterval.symm_lt_comm] at h
    simp only [g,G,event,jump,mixed,seg,cube,mem_union,mem_inter_iff,Set.mem_sdiff,mem_prod,
      mem_Ioc,mem_preimage,mem_ofPred_eq,reflT]
    grind
  have hj : both G =ᵐ[volume] both (jump (σ q) 1 g) := by
    have hl : MeasurePreserving left volume volume := measurePreserving_snd.comp rot_pres
    have hr : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
    filter_upwards [hl.quasiMeasurePreserving.tendsto_ae.eventually he,
      hr.quasiMeasurePreserving.tendsto_ae.eventually he] with p hl hr
    exact and_congr hl hr
  have h4 : MeasurePreserving (fun p : Tree.Quad => (σ p.1,reflT p.2)) volume volume :=
    unitInterval.measurePreserving_symm.prod reflT_mp
  exact ⟨(reflT_mp.measureReal_preimage hp.nullMeasurableSet).symm.trans (measureReal_congr he),
    (h4.measureReal_preimage (both_meas hp).nullMeasurableSet).symm.trans (measureReal_congr hj)⟩

theorem Onset.strict_price {f : Rule} {τ : ℝ} (a : Onset τ f) : 1-τ < 1/9 := by
  apply Sharp.strict_endpoint (by linarith [a.lower]) a.balance
    (show 3/512 < gamma by linarith [gamma_bounds.1,gamma_lower])
  intro hd hq ht hA hB
  have he : lowerCut (flipOuter f) = lowerCut f := Subtype.ext (ht.trans hq.symm)
  obtain ⟨g,hg,hsub,hm,hj⟩ := binary_as_jump a.meas (a.forced_binary he hA hB)
  let s := σ (lowerCut f)
  have hs : (s:ℝ) = 2/3 := by
    change 1-(lowerCut f:ℝ) = _
    linarith
  have hu : s ≤ (1:I) := s.2.2
  have hh := support_on_cube (τ := 4/9) (by norm_num) (flip_meas s hg) (flip_sub _ _)
  rw [flip_M hg hsub,flip_J hg hsub,hs] at hh
  have hc := a.contact.1
  change M (event f) = M (jump s 1 g) at hm
  change J (event f) = J (jump s 1 g) at hj
  rw [hm,hj,jump_M hu hsub,jump_J hu hsub,hs,show ((1:I):ℝ) = 1 from rfl,
    show τ = 8/9 by linarith] at hc
  linarith only [hh,hc]

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.strict_price
