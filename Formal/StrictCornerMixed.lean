module

public import StrictCornerEdges

@[expose] public section


/-! W09. One initial endpoint makes the two adjacent trial sets exact. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

include a b c d
theorem initial_narrow :
    ∀ᵐ x:I,x∈initial g l → x∈narrow g l ∧ rightCost g l x=0 ∧ leftCost g l x=0 := by
  filter_upwards [d.levels] with x hx hi
  obtain ⟨hl,hr⟩ := hx hi
  refine ⟨⟨initial_cradle d hi,?_,?_⟩,sub_eq_zero.mpr hr.symm,sub_eq_zero.mpr hl.symm⟩
  · rw [rightCost,hr,sub_self];exact c.pos
  rw [leftCost,hl,sub_self];exact half_pos c.pos

theorem contract_eq :
    ∀ᵐ v:Pair,v.1∈narrow g l → v.2∈narrow g l → v.1∈initial g l ∨ v.2∈initial g l →
      K h v.1 v.2=commonK g h v.1 v.2 + contract g l v.1 v.2 := by
  have ht := trace_table a b c d.phase
  have hc := corner_true a b c d
  filter_upwards [ae_before c.blocks.residual,ae_after c.blocks.residual,ae_before ht,ae_after ht,ae_before hc,ae_after hc,
    ae_before (Pins.outer a b c),ae_after (Pins.outer a b c),ae_after (A_zero_of a b c d.phase.toBorder),
    edges_cash a b c d.phase.toBorder,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (level_out a c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (level_in a c d)),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (out_region a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (in_region a b c d)),offer a b c d]
    with v hvv hvv' hi ho hc hc' hp hp' ha he h₁ h₂ h₃ h₄ hb hx hy hh
  have hq := (child_gap a c.blocks).1
  have hx₀ := hx.1.1.1
  have hy₀ := hy.1.1.1
  rw [←hb hx₀ hy₀]
  apply pay_congr c
  · filter_upwards [hvv,hi,hc,hp,h₁,h₃,(he hx₀ hy₀).2.2.1,zone g l] with z hvv hi hc hp ht hr hu hz
    have low (h₀:z<lowerCut g) : z∈inc h v.1 v.2 ↔ z∈offerIn g l v.1 :=
      iff_of_false (hp.stop h₀ hx₀.1) (fun h => h₀.not_gt h.1)
    rcases hz with h'|h'|h'|h'
    · exact low (h'.trans_le a.term.sel.orient)
    · exact low h'.2
    · change h (z,v)=true ↔ lowerCut g<z ∧ ¬(z∈J g l ∧ outDeg g (z,v.1)≤l)
      rw [and_iff_right h'.1,and_iff_right h']
      rcases hh with hh|hh
      · by_cases hr':z∈rightSet g l
        · exact iff_of_true (hc hr' hx₀ hy.1.2 (.inr hy)) (fun e => (hr h' hx₀ e).1 hr')
        exact iff_of_false (fun e => cut_high a.flat.alt (ht ⟨h',hr'⟩ hh) hy₀.2
          ((hvv h'.2 hx₀.2 hy₀.2).symm.trans e)) (not_not.mpr (ht ⟨h',hr'⟩ hh))
      have hv := hi.right hx.1.1 hh
      simp only [h',true_and,or_iff_left h'.1.not_gt] at hv
      exact (not_iff_not.mp (hv.trans not_not.symm))
    exact iff_of_true (hu h') ⟨hq.trans h',fun e => h'.not_gt e.1.2⟩
  filter_upwards [hvv',ho,hc',hp',ha,h₂,h₄,(he hx₀ hy₀).2.2.2,zone g l] with z hvv ho hc hp hz ht hr hu hw
  rcases hw with h'|h'|h'|h'
  · exact iff_of_false (hp.last (a.term.sel.orient.trans_lt hy₀.1) h')
      (fun h => (h'.trans_le a.term.sel.orient).not_gt h.1)
  · exact iff_of_false (hz hx₀ hy.1.2 h') (fun h => h'.2.not_gt h.1)
  · change h (v.1,v.2,z)=true ↔ lowerCut g<z ∧ ¬(z∈J g l ∧ inDeg g (v.2,z)≤l)
    rw [and_iff_right h'.1,and_iff_right h']
    rcases hh with hh|hh
    · have hv := ho.left hh hy.1.2
      simp only [h',true_and,or_iff_left h'.1.not_gt] at hv
      exact (not_iff_not.mp (hv.trans not_not.symm))
    by_cases hr':z∈leftSet g l
    · exact iff_of_true (hc hx.1.1 hy₀ hr' (.inl hx)) (fun e => (hr hy₀ h' e).2 hr')
    exact iff_of_false (fun e => cut_high (flipOuter_alt a.flat.alt) (x:=z) (y:=v.2)
      (ht hh ⟨h',hr'⟩) hx₀.2 ((hvv hx₀.2 hy₀.2 h'.2).symm.trans e)) (not_not.mpr (ht hh ⟨h',hr'⟩))
  exact iff_of_true (hu h') ⟨hq.trans h',fun e => h'.not_gt e.1.2⟩

#print axioms contract_eq


end Colouring.Continuum.Residual.Arms
