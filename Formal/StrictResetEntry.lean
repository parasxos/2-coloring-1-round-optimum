module

public import StrictResetFrame

@[expose] public section


/-! A09. The ordered test (7) holds simultaneously at almost all residual pairs. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

private theorem pin :
    ∀ᵐ v : T, v.1 < lowerCut g → σ (lowerCut (flipOuter g)) < v.2.1 → h v ≠ true := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.idle,mp.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with v hv hn hx hi hb
  rw [hv (.inl (fun h => hx.not_gt h.1))] at hb
  have hj : v.2.2 < 1 := lt_of_le_of_ne v.2.2.2.2 hn
  have h₁ : v.2.1 ≤ upperTrace g v.1 :=
    (threshold_of_bit a.flat.alt hb).trans (threshold_le_upperTrace _ _ hj)
  exact hi.not_ge (h₁.trans (a.flat.cap _ hx))

theorem entries (z : Zone f g l) :
    ∀ᵐ v:Pair, σ (lowerCut (flipOuter g)) < v.1 → v.1<σ l → lowerCut g<v.2 →
      v.2<σ l → Entry f g h l v.1 v.2 := by
  let r:I := ⟨t g+0.008, by linarith only [show 0≤t g from (lowerCut _).2.1],z.top.le⟩
  have h₁ : MeasurePreserving (Prod.fst:Pair → I) volume volume := measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.snd:Pair → I) volume volume := measurePreserving_snd
  filter_upwards [ae_before b.residual,ae_after b.residual,ae_before (b.upper_pin a),
    ae_before (b.pin a),ae_after (b.low_out a),b.force,
    h₁.quasiMeasurePreserving.ae (ae_rev (b.in_clean a)),
    h₁.quasiMeasurePreserving.ae (ae_rev (b.in_first a)),
    h₂.quasiMeasurePreserving.ae (ae_fwd (b.out_cap a)),ordered_fill b.meas b.opt (σ l) r]
    with v hr hr' hu hp ho hf hc hi hd ha hv hv' hw hw'
  have hu' : ∀ᵐ x:I, (σ l<x → h (x,v.1,v.2)=true) ∧ (h (x,v.1,v.2)=true → lowerCut g<x) := by
    filter_upwards [hu,hp,volume.ae_ne (lowerCut g)] with x hx hx' he
    exact ⟨fun h => hx h (z.less'.trans hv) hv' hw,fun hb =>
      lt_of_le_of_ne (le_of_not_gt fun h => hx' h hv hb) he.symm⟩
  have ho' : ∀ᵐ y:I, y<lowerCut (flipOuter g) → h (v.1,v.2,y)≠true :=
    ho.mono fun _ hy => hy (z.last.trans hw)
  refine ⟨hr.mono fun _ hx hx' => hx hx' hv' hw',hu',direct_low z b.meas hu' ?_ hd
    (r:=r) rfl ha,?_,?_,hr'.mono fun _ hz => hz hv' hw',ho'⟩
  · filter_upwards [ho',volume.ae_ne (lowerCut (flipOuter g))] with y hy hy' ht
    exact lt_of_le_of_ne (le_of_not_gt fun h => hy h ht) hy'.symm
  · intro h'
    filter_upwards [hc,hf] with x hx hx' ht
    exact hx'.1 (by linarith only [hx ht,h'])
  · intro h'
    filter_upwards [hi,hf] with x hx hx' ht
    exact hx'.1 (by linarith only [hx ht,h'])

end Prefix
#print axioms Prefix.entries

end Colouring.Continuum.Strip
