module

public import StrictHighMissing

@[expose] public section


/-! P15. Mixed Hessian contraction on the full shorter lower interval,
with exact equality on the initial class. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
variable {f g : Rule} {e X s m : I}

def mixedSum (g : Rule) (x y : I) := F₂ g x y + F₂ g y x + 2*m₁ g x

lemma mixed_bound (a : Endpoint f g e X s m) :
    ∀ᵐ y : I, m < y → ∀ᵐ x : I, x < lowerCut (flipOuter g) →
      mixedSum g x y ≤ highBase g + rebate g x ∧
      (x < s → mixedSum g x y = highBase g) := by
  have hh := a.term.sel
  have hm : upperCut (flipOuter g) = upperCut (flipOuter f) :=
    measureReal_congr (a.dual.mono fun _ he => by simp [he])
  have hb : bCut g = 1-(m:ℝ) := by rw [bCut,hm,a.top]; rfl
  have hq : q g = q f := congrArg Subtype.val a.left
  have hv : ∀ᵐ x, x < lowerCut (flipOuter g) →
      (upperTrace (flipOuter g) x:ℝ) ≤ upperCut (flipOuter g) := by
    filter_upwards [a.dual] with x hx
    rw [a.right,hx,hm]
    intro l
    exact (a.active.proj.caps.2 _ l).trans (sub_le_comm.mp a.active.proj.orient.2.le)
  have he : ∀ᵐ z : I, lowerCut (flipOuter g) < z →
      upperCut (flipOuter g) ≤ (upperTrace (flipOuter g) z:ℝ) :=
    Eventually.of_forall fun _ h' => (upper_le_plateau _).trans
      (trace_lower_plateau (flipOuter_meas hh.meas) (flipOuter_alt hh.alt)
        (flipOuter_minimal hh.meas hh.min) h')
  filter_upwards [high_price a.term,regular_high a.term] with y hp hy
  intro l
  obtain ⟨hl,hr⟩ := hy l
  rw [← hb] at hp
  filter_upwards [hl.combo_bound hr hh.meas hh.alt hh.min hp he,hv,
    hl.combo hr hh.meas hh.alt hh.min,a.init.flat,volume.ae_ne (0:I)]
    with x hx hx' h₀ hf hn
  intro htx
  have hxq := htx.trans_le hh.orient
  refine ⟨hx hxq htx (hx' htx),fun hs => ?_⟩
  have h₁ := hf hs
  have h₂ : (upperTrace g x:ℝ) ≤ upperCut g := by
    rw [h₁.1]; exact upper_cut_ge hh.meas hh.alt hh.min
  have hz : 0 < x := lt_of_le_of_ne x.2.1 hn.symm
  have ha := hl.missing hh.meas hh.alt hh.min hz (c:=1)
    (Eventually.of_forall fun _ _ => sub_le_self _ (upperTrace g _).2.1)
  have hd := hr.missing (flipOuter_meas hh.meas) (flipOuter_alt hh.alt)
    (flipOuter_minimal hh.meas hh.min) hz (c:=1)
    (Eventually.of_forall fun _ _ => sub_le_self _ (upperTrace (flipOuter g) _).2.1)
  rw [h₁.1] at ha
  rw [h₁.2] at hd
  rw [mixedSum,h₀ hxq htx h₂ (hx' htx),highBase]
  unfold q at ha hd
  linarith only [ha.1,ha.2,hd.1,hd.2]

lemma mixed_meas (hf : Measurable g) :
    Measurable (fun p : I × I => mixedSum g p.2 p.1) :=
  (((F₂_bd hf).meas.comp measurable_swap).add (F₂_bd hf).meas).add
    (measurable_const.mul ((m₁_bd hf).meas.comp measurable_snd))

lemma rebate_meas (ha : Alternating g) : Measurable (rebate g) := by
  have hr : Measurable (V g) :=
    (upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val.sub measurable_const
  have hv : Measurable (V (flipOuter g)) :=
    (upperTrace_mono ha).measurable.subtype_val.sub measurable_const
  exact ((measurable_const.mul hr).sub (measurable_const.mul hv)).add
    (measurable_const.mul (hv.min measurable_const))

theorem mixed_general (a : Endpoint f g e X s m) :
    ∃ C : ℝ, (∀ᵐ p:I×I, p.1 < lowerCut (flipOuter g) → m < p.2 →
      F₂ g p.1 p.2+F₂ g p.2 p.1+2*m₁ g p.1 ≤ C+bCut g*V g p.1-bCut g*V (flipOuter g) p.1 +
        (t g+bCut g)*min (V (flipOuter g) p.1) (upperCut g-q g)) ∧
      ∀ᵐ p:I×I, p.1 < s → m < p.2 → F₂ g p.1 p.2+F₂ g p.2 p.1+2*m₁ g p.1 = C := by
  have hs := mixed_meas a.term.sel.meas
  have hp := rebate_meas a.term.sel.alt
  have hm : MeasurableSet {p : I × I | m < p.1 → p.2 < lowerCut (flipOuter g) →
      mixedSum g p.2 p.1 ≤ highBase g + rebate g p.2 ∧
      (p.2 < s → mixedSum g p.2 p.1 = highBase g)} :=
    (measurableSet_lt measurable_const measurable_fst).imp
      ((measurableSet_lt measurable_snd measurable_const).imp
        ((measurableSet_le hs (measurable_const.add (hp.comp measurable_snd))).inter
          ((measurableSet_lt measurable_snd measurable_const).imp (measurableSet_eq_fun hs measurable_const))))
  have he : ∀ᵐ p : I × I, m < p.1 → p.2 < lowerCut (flipOuter g) →
      mixedSum g p.2 p.1 ≤ highBase g + rebate g p.2 ∧
      (p.2 < s → mixedSum g p.2 p.1 = highBase g) := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [mixed_bound a] with y hy
    by_cases h : m < y
    · exact (hy h).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => (h h').elim
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have hb := mp.quasiMeasurePreserving.ae he
  refine ⟨highBase g,?_,hb.mono fun _ h l r => (h r (l.trans_le a.init.low)).2 l⟩
  filter_upwards [hb] with p h
  intro l r
  refine (h r l).1.trans_eq ?_
  simp only [Prod.swap,rebate]
  ring

#print axioms mixed_general
end Colouring.Continuum.Hessian
