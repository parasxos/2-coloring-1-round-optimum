module

public import TreeTerminalActive

@[expose] public section


/-! Any active column below the terminal length contains a positive
threshold below the shorter lower cut. Equality in the response
inequality is excluded by the interior tie theorem. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ZPlateau

variable {f : Rule} {m i : I}

private theorem cap_column (a : Terminal f m)
    (hi : ∀ᵐ z : I, z < lowerCut (flipOuter f) → threshold f (z,i) = 0)
    {x : I} (hx : 0 < x) : (inDeg f (x,i):ℝ) ≤ 1 - t f := by
  have he : {z | f (z,x,i) = true} ≤ᵐ[volume] Ici (lowerCut (flipOuter f)) := by
    filter_upwards [hi] with z hz
    intro ht
    exact le_of_not_gt fun hu => (threshold_pos a.sel.alt hx ht).ne' (hz hu)
  have hh := len_ae he
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)] at hh
  exact hh

private theorem pin (a : Terminal f m) :
    ∀ᵐ p : I×I, ∀ᵐ x : I, (inDeg f (x,p.1):ℝ) ≤ 1-t f →
      (outDeg f p:ℝ) ≤ t f → f (x,p) = true := by
  have hm : MeasurePreserving (Prod.swap : (I × I) × I → T) volume volume :=
    Measure.measurePreserving_swap
  have he := hm.quasiMeasurePreserving.ae (endpoint_ties a.sel.meas a.sel.alt a.sel.best)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [prior_response a.sel.min a.sel.meas,Measure.ae_ae_of_ae_prod he] with p hp hh
  filter_upwards [hp,hh] with x hx hx'
  intro hn hd
  refine hx.mpr (lt_of_le_of_ne (by linarith only [hn,hd]) ?_)
  intro ht
  have hs : (inDeg f (x,p.1):ℝ) = 1 ∨ (outDeg f p:ℝ) = 1 :=
    (hx' ht).imp And.left And.right
  rcases hs with hl|hr
  · linarith only [hl,hn,tpos a.sel]
  have h₀ : t f < 1 := by linarith only [a.sel.cuts.2.2.2.2.2,qpos a.sel]
  linarith only [hr,hd,h₀]

theorem active_column (a : Terminal f m) (hl : upperCut f < 1-t f) :
    ∀ᵐ i : I, i < σ m → lowerCut f < upperTrace f i →
      ¬ (∀ᵐ z : I, z < lowerCut (flipOuter f) → threshold f (z,i) = 0) := by
  have he := a.pin.and (full_implies_zero a.sel.meas a.sel.min)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with i hi
  intro hi₀ hr hz
  have h₀ : volume (Ioo (lowerCut f) (upperTrace f i)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)).ne'
  obtain ⟨y,hy,⟨hy₁,hy₂⟩,hy₃⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀
    (ae_restrict_of_ae (hi.and (a.outgoing_bound hl)))
  have hh : ∀ᵐ x : I, f (x,i,y) = true := by
    filter_upwards [hy₁,volume.ae_ne (0:I)] with x hx hn
    exact hx (a.cap_column hz (lt_of_le_of_ne x.2.1 (Ne.symm hn))) (hy₃ hy.1 i hi₀).2
  have hn : (inDeg f (i,y):ℝ) = 1 := by
    change volume.real {x | f (x,i,y) = true} = 1
    have hu : {x | f (x,i,y) = true} =ᵐ[volume] univ :=
      hh.mono fun _ he => iff_of_true he (mem_univ _)
    rw [measureReal_congr hu,probReal_univ]
  exact hy.2.not_ge (le_of_outDeg_zero a.sel.alt (hy₂.1 hn))

theorem active_width (a : Terminal f m) (hl : upperCut f < 1-t f) {c : ℝ}
    (hc : ∀ᵐ y : I, y < lowerCut (flipOuter f) →
      (upperTrace (flipOuter f) y:ℝ) ≤ 1-q f-c) :
    ∀ᵐ i : I, i < σ m → lowerCut f < upperTrace f i →
      q f+c < (upperTrace f i:ℝ) := by
  have hp := a.sel.lower_sign
  rw [Measure.volume_eq_prod] at hp
  have h₀ := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  filter_upwards [a.active_column hl,h₀] with i hi hi'
  intro h₁ h₂
  by_contra! h
  apply hi h₁ h₂
  filter_upwards [hc,hi'] with y hy hy'
  intro he
  exact le_antisymm (le_of_not_gt (fun hz =>
    (hy' he (show i < lowerCut f from (show (i:ℝ)<t f from
      (show (i:ℝ)<1-(m:ℝ) from h₁).trans_le a.low).trans_le
        (qt a.sel).2.1)).mp hz |>.not_ge
      (by dsimp only [Prod.swap] at *; linarith only [h,hy he]))) (threshold _ _).2.1

#print axioms active_width
end Colouring.Continuum.Terminal
