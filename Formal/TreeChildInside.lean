module

public import TreeChildFreeLaw

@[expose] public section


/-! W03. Interior and interface actions after the first reflection. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ} {ρ : I → I}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r) (d : Turn (H g l r) ρ)

structure Inner (g h : Rule) (l : I) (r : ℝ) (ρ : I → I) (v:T) : Prop where
  left : v.1∈H g l r → v.2.1∈H g l r → v.2.2∈J g l →
    1-W h v.1 v.2.1 v.2.2 = incomingTrace g l (ρ v.2.1,v.2.2)
  right : v.1∈J g l → v.2.1∈H g l r → v.2.2∈H g l r →
    1-W h v.1 v.2.1 v.2.2 = outgoingTrace g l (v.1,v.2.1)
  band : v.1∈J g l → v.2.1∈H g l r → v.2.2∈Strip.band g → h v≠true
  B : v.1∈H g l r → v.2.1∈Strip.band g → v.2.2∈Strip.band g → h v=true
  square : v.1∈H g l r → v.2.1∈J g l → v.2.2∈H g l r → h v=true

include u
lemma Phase.rank {x : I} (hx : x∈H g l r) : 1-(x:ℝ)<q g := by
  have he := hx.2
  rw [unitInterval.coe_symm_eq] at he
  linarith only [he,u.short,Mark.height_gap g l]

include a b c
theorem no_left :
    ∀ᵐ v:T,v.1∈H g l r → v.2.1∈J g l → v.2.2∈J g l → h v≠true → v.2.2∉leftSet g l := by
  filter_upwards [residual_in a c,measurePreserving_snd.quasiMeasurePreserving.ae
    (border_costs a b c u.left u.right)] with v hv hb hx hi hy hn h'
  exact (u.rank hx).not_ge ((hb hi hy).1 h' |>.le.trans (hv hx.1 hi hy hn))

theorem no_right :
    ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l → v.2.2∈H g l r → h v≠true → v.1∉rightSet g l := by
  filter_upwards [residual_out a c,at_first
    (border_costs a b c u.left u.right)] with v hv hb hx hi hy hn h'
  exact (u.rank hy).not_ge ((hb hx hi).2 h' |>.le.trans (hv hx hi hy.1 hn))

include d
theorem convert_forward : Forward g (converted g h l ρ) l r := by
  have hs := (u.gates d).switch_pres
  filter_upwards [hs.quasiMeasurePreserving.ae (u.forward.and (no_left a b c u))]
    with v hv hx hi hy hn
  have hx' := (d.stable _).mpr hx
  have hi' := (d.superset (H_J g l r) _).mpr hi
  change h (ρ v.1,choose (rightSet g l) ρ v.1 v.2.1,v.2.2) ≠ true at hn
  rw [choose,ite_eq_left (u.sa hx)] at hn
  simp only [switch,choose,u.sa hx,ite_true] at hv
  have he := hv.2 hx' hi' hy hn
  have hy' := d.fix _ (mt (fun h => u.sb h) he)
  filter_upwards [hv.1 hx' hi' hy hn] with z hz hz'
  simpa only [converted,Function.comp_apply,switch,choose,hy',ite_self] using hz hz'

theorem convert_backward : Backward g (converted g h l ρ) l r := by
  have hs := (u.gates d).switch_pres
  filter_upwards [hs.quasiMeasurePreserving.ae (u.backward.and (no_right a b c u))]
    with v hv hx hi hy hn
  have hx' := (d.superset (H_J g l r) _).mpr hx
  have hi' : choose (rightSet g l) ρ v.1 v.2.1 ∈ J g l := by
    unfold choose
    split
    · exact (d.superset (H_J g l r) _).mpr hi
    exact hi
  have he := hv.2 hx' hi' hy hn
  have ht := mt (d.superset u.sa v.1).mpr he
  have h₀ := d.fix _ (mt (fun h => u.sa h) ht)
  filter_upwards [d.mp.quasiMeasurePreserving.ae (hv.1 hx' hi' hy hn)] with z hz hz'
  have hu := hz ((d.superset (H_J g l r) _).mpr hz')
  simpa only [converted,switch,Function.comp_apply,choose,h₀,ht,ite_false,ite_self] using hu

omit a b c u d in
private lemma eq_ind {v:T} {p:Prop} (ht:h v≠true ↔ p) {α:Type} {A:Set α} {x:α}
    (ha:x∈A ↔ p) : 1-W h v.1 v.2.1 v.2.2=A.indicator (1:α→ℝ) x := by
  by_cases hp : p
  · rw [W_false (ht.mpr hp),indicator_of_mem (ha.mpr hp),Pi.one_apply,sub_zero]
  rw [W_true (of_not_not (mt ht.mp hp)),indicator_of_notMem (mt ha.mp hp),sub_self]

theorem convert_inner : ∀ᵐ v:T, Inner g (converted g h l ρ) l r ρ v := by
  have hs := (u.gates d).switch_pres
  have hr := spectator_right a b c u.toBorder u.backward
  filter_upwards [hs.quasiMeasurePreserving.ae (spectator_left a b c u.toBorder u.forward),
    hs.quasiMeasurePreserving.ae (no_right a b c u),hs.quasiMeasurePreserving.ae
    (no_left a b c u),hs.quasiMeasurePreserving.ae (A_zero_of a b c u.toBorder),
    hs.quasiMeasurePreserving.ae (B_one_of a b c u.toBorder),hr,no_right a b c u]
    with v hL hR hS hA hB hr hh
  have hm := d.superset (H_J g l r) v.1
  have he := (d.stable v.1).mpr
  have hi (hx : v.2.1∈H g l r) : choose (rightSet g l) ρ v.1 v.2.1 ∈ H g l r := by
    unfold choose
    split
    · exact (d.stable _).mpr hx
    exact hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hx hc hy
    have hu := hL (he hx) (u.sb (hi hc)) hy
    change 1-W h (ρ v.1) (choose (rightSet g l) ρ v.1 v.2.1) v.2.2=_
    apply eq_ind (v:=switch (rightSet g l) ρ v) hu
    simp only [switch,choose,u.sa hx,ite_true,mem_setOf_eq]
  · intro hx hc hy
    have ht : converted g h l ρ v≠true ↔ outDeg g (v.1,v.2.1) ≤ l := by
      by_cases hw : v.1∈rightSet g l
      · exact iff_of_false (fun h => hR (hm.mpr hx) (hi hc).1 hy h ((d.superset u.sa _).mpr hw))
          (fun h => hh hx hc.1 hy ((hr hx (u.sa hc) hy).mpr h) hw)
      have hd := d.fix _ (mt (fun h => u.sa h) hw)
      simpa only [converted,Function.comp_apply,switch,choose,hd,hw,ite_false] using hr hx (u.sa hc) hy
    exact eq_ind ht Iff.rfl
  · exact fun hx hc hy => hA (hm.mpr hx) (u.sb (hi hc)) hy
  · intro hx hc hy
    have he' : v.2.1∉rightSet g l := fun h => hc.2.not_gt h.1.1
    have ht : choose (rightSet g l) ρ v.1 v.2.1=v.2.1 := by
      simp only [choose,d.fix _ (mt (fun h => u.sa h) he'),ite_self]
    exact hB (u.sb (he hx)) (show choose (rightSet g l) ρ v.1 v.2.1∈Strip.band g from
      ht.symm ▸ hc) hy
  intro hx hc hy
  have ht : choose (rightSet g l) ρ v.1 v.2.1 ∈ J g l := by
    unfold choose
    split
    · exact (d.superset (H_J g l r) _).mpr hc
    exact hc
  exact of_not_not fun h => hS (he hx) ht hy.1 h (u.sb hy)

#print axioms convert_inner
#print axioms convert_forward
#print axioms convert_backward
end Colouring.Continuum.Residual.Arms
