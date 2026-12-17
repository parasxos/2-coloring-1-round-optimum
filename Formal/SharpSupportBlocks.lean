module

public import StrictWeightedData

@[expose] public section


/-! W06. Retained marked mass before complementing the parent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Mark
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d:Regime g h l)


private lemma incoming_total {A B C:Set I} (hh:Measurable h) :
    (∫ v in A ×ˢ B ×ˢ C,bits h v)=∫ v in B ×ˢ C,Mark.prev h A v := by
  have hi : Integrable (fun v:I×Pair => bits h v)
      ((volume.restrict A).prod (volume.restrict (B ×ˢ C))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (bbits hh).int.integrableOn
  rw [Measure.volume_eq_prod (α:=I) (β:=Pair),setIntegral_prod _ (bbits hh).int.integrableOn,
    integral_integral_swap (f:=fun x v => bits h (x,v)) hi]
  rfl

include a b c d
private lemma band_pair_mass :
    (∫ v in J g l ×ˢ Strip.band g ×ˢ Strip.band g,bits h v) =
      Large.gap g^2*β g l := by
  rw [incoming_total c.blocks.meas]
  have he : (∫ v in Strip.band g ×ˢ Strip.band g, Mark.prev h (J g l) v)=
      (∫ _ in Strip.band g ×ˢ Strip.band g,β g l) :=
    setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
      ((B_mass a b c d).mono fun _ hv h => hv h.1 h.2)
  rw [he,setIntegral_const,smul_eq_mul,Tree.vprod,band_mass a.term.sel,sq]

private lemma band_single_mass :
    (∫ v in J g l ×ˢ J g l ×ˢ Strip.band g,bits h v) = Large.gap g*Arms.U g l := by
  rw [incoming_total c.blocks.meas,
    boxes c.blocks.meas measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo]
  exact A_integral a b c d

private lemma split_actions :
    (∫ v in breadth g l ×ˢ breadth g l ×ˢ breadth g l,bits h v) =
      (∫ v in J g l ×ˢ J g l ×ˢ J g l,bits h v)+Large.gap g*Arms.U g l+
      Large.gap g^2*β g l+volume.real (breadth g l ×ˢ Strip.band g ×ˢ J g l) := by
  let R := J g l
  let X := Strip.band g
  let Q := breadth g l
  have hm : MeasurableSet R := measurableSet_Ioo
  have hx : MeasurableSet X := measurableSet_Ioo
  have hq : MeasurableSet Q := measurableSet_Ioo
  have hr : R⊆Q := fun _ h => ⟨a.term.sel.orient.trans_lt h.1,h.2⟩
  have ht : X⊆Q := fun _ h => ⟨h.1,h.2.trans (child_gap a c.blocks).1⟩
  have hi := (bbits c.blocks.meas).int
  have hi₀ := hi.indicator (hm.prod (hm.prod hm))
  have hi₁ := hi.indicator (hm.prod (hm.prod hx))
  have hi₂ := hi.indicator (hm.prod (hx.prod hx))
  erw [←band_single_mass a b c d,←band_pair_mass a b c d,←integral_indicator_one (hq.prod (hx.prod hm)),
    ←integral_indicator (hm.prod (hm.prod hm)),←integral_indicator (hm.prod (hm.prod hx)),
    ←integral_indicator (hm.prod (hx.prod hx)),←integral_add hi₀ hi₁,
    ←integral_add (hi₀.add hi₁) hi₂,←integral_add ((hi₀.add hi₁).add hi₂)
      ((integrable_const 1).indicator (hq.prod (hx.prod hm))),
    ←integral_indicator (hq.prod (hq.prod hq))]
  apply integral_congr_ae
  filter_upwards [Residual.Pins.outer a b c,cube_zero_of a b c d.phase.toBorder,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v ho hc h₁ h₂ h₃
  simp only [Pi.add_apply]
  have locate (x:I) (hx:x∈Q) (hn:x≠lowerCut g) : (x∈R ∧ x∉X) ∨ (x∈X ∧ x∉R) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact .inr ⟨⟨hx.1,h⟩,fun p => h.not_gt p.1⟩
    exact .inl ⟨⟨h,hx.2⟩,fun p => h.not_gt p.2⟩
  by_cases hv:v∈Q ×ˢ Q ×ˢ Q
  · rw [indicator_of_mem hv]
    have h₀ (a:v.1∈X) (b:v.2.1∈R) : bits h v=0 := Hessian.W_false (ho.stop a.2 b.1)
    have h₄ (a:v.2.1∈X) (b:v.2.2∈R) : bits h v=1 := Hessian.W_true (ho.high a.2 b.1)
    have h₅ (a:v.1∈X) (b:v.2.1∈X) (c:v.2.2∈X) : bits h v=0 := Hessian.W_false (hc a b c)
    rcases locate _ hv.1 h₁ with ⟨hx₁,hx₂⟩|⟨hx₁,hx₂⟩ <;>
      rcases locate _ hv.2.1 h₂ with ⟨hy₁,hy₂⟩|⟨hy₁,hy₂⟩ <;>
      rcases locate _ hv.2.2 h₃ with ⟨hz₁,hz₂⟩|⟨hz₁,hz₂⟩ <;>
      simp only [Set.indicator,mem_prod,hv.1,hx₁,hx₂,hy₁,hy₂,hz₁,hz₂,
        and_true,and_false,ite_true,ite_false,zero_add,add_zero] <;>
      first | exact h₀ hx₁ hy₁ | exact h₄ hy₁ hz₁ | exact h₅ hx₁ hy₁ hz₁
  rw [indicator_of_notMem hv,indicator_of_notMem
    (show v∉R ×ˢ R ×ˢ R from fun h => hv ⟨hr h.1,hr h.2.1,hr h.2.2⟩),
    indicator_of_notMem (show v∉R ×ˢ R ×ˢ X from fun h => hv ⟨hr h.1,hr h.2.1,ht h.2.2⟩),
    indicator_of_notMem (show v∉R ×ˢ X ×ˢ X from fun h => hv ⟨hr h.1,ht h.2.1,ht h.2.2⟩),
    indicator_of_notMem (show v∉Q ×ˢ X ×ˢ R from fun h => hv ⟨h.1,ht h.2.1,hr h.2.2⟩)]
  ring

omit d in
lemma breadth_mass :
    Tree.M (piece g g (σ l)) = upperMass h (breadth g l) := by
  let Q := breadth g l
  have hm : MeasurableSet Q := measurableSet_Ioo
  rw [Tree.M,←integral_indicator_one (piece_meas a.flat.meas g (σ l)),upperMass,
    ←integral_indicator (hm.prod (hm.prod hm))]
  apply integral_congr_ae
  filter_upwards [c.blocks.residual] with v hv
  by_cases hh:v∈Q ×ˢ Q ×ˢ Q
  · rw [indicator_of_mem hh]
    have he := hv hh.1.2 hh.2.1.2 hh.2.2.2
    by_cases hw:h v=true
    · rw [indicator_of_notMem (show v∉piece g g (σ l) from fun he' => he'.1 (he.symm.trans hw)),
        show bits h v=1 from Hessian.W_true hw,sub_self]
    rw [indicator_of_mem (show v∈piece g g (σ l) from ⟨fun h => hw (he.trans h),hh⟩),
      show bits h v=0 from Hessian.W_false hw,sub_zero,Pi.one_apply]
  rw [indicator_of_notMem hh,indicator_of_notMem (show v∉piece g g (σ l) from fun h => hh h.2)]

theorem adjusted_mass :
    ivol (q g) (t g) (u g) (bCut f) (l:ℝ) =
    rawMass g h l-Large.gap g*Arms.U g l-Large.gap g^2*β g l+
      2*Strip.L g l^2*Large.gap g+2*Strip.L g l*Large.gap g^2+Large.gap g^3 := by
  have h₁ : volume.real (J g l)=Strip.L g l := massIoo (child_gap a c.blocks).1.le
  have h₂ : volume.real (breadth g l)=Strip.L g l+Large.gap g := by
    rw [massIoo (a.term.sel.orient.trans (child_gap a c.blocks).1.le)]
    change (σ l:ℝ)-t g=_
    unfold Strip.L Large.gap q
    ring
  have hh := (bbits c.blocks.meas).int
  rw [←interval_mass a b c,breadth_mass a b c,upperMass,rawMass,
    integral_sub (integrable_const _) hh.integrableOn,
    integral_sub (integrable_const _) hh.integrableOn,split_actions a b c d,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  simp only [Tree.vprod,h₁,h₂,band_mass a.term.sel]
  ring

#print axioms adjusted_mass
end Colouring.Continuum.Residual.Arms
