module

public import TreeSwapValid

@[expose] public section


/-! R13 and W06. An ambient action table and the three changes from
a representative in the last prefix strip. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)

structure Tables where
  L : Stripe.Table
  C : Stripe.Table
  R : Stripe.Table
  left : Stripe.Bit L
  center : Stripe.Bit C
  right : Stripe.Bit R

def Tables.score (h:Rule) (A:Tables) := Stripe.score h A.L A.C A.R

def orig (h:Rule) (hh:Measurable h) (x:I) : Tables :=
  ⟨Stripe.left h x,Stripe.center h x,Stripe.right h x,
    Stripe.left_bit hh x,Stripe.center_bit hh x,Stripe.right_bit hh x⟩

lemma orig_score {h:Rule} (hh:Measurable h) (ho:Tree.Best 1 (event h)) :
    ∀ᵐ x:I,(orig h hh x).score h=3*Tree.M (event h)-4*Tree.J (event h) := by
  filter_upwards [ho.clone_constant (event_meas hh)] with x he
  rw [Tables.score,orig]
  simp only [Stripe.score_orig hh,he,mul_one]

structure Basis (g : Rule) (l w : I) (A:Tables) (v:Pair) : Prop where
  L : v.1∈J g l ∪ Strip.band g → (A.L v=1 ↔ small g<v.2)
  R : v.2∈J g l ∪ E₁ l w → (A.R v=1 ↔ lowerCut g<v.1)
  row : v.1∈J g l ∪ E₁ l w → (A.C v=1 ↔ σ l<v.2)
  col : v.2∈J g l ∪ Strip.band g → (A.C v=1 ↔ w<v.1)

structure Change (g:Rule) (l w : I) (T:Plan) (A B:Tables) (v:Pair) : Prop where
  L : B.L v-A.L v=
    (J g l ×ˢ J g l).indicator (fun z => -T.L z) v +
    (J g l ×ˢ Strip.band g).indicator (fun z => T.X z.1-1) v +
    (Strip.band g ×ˢ Strip.band g).indicator (fun _ => T.b-1) v
  R : B.R v-A.R v=
    (J g l ×ˢ J g l).indicator (fun z => -T.R z) v +
    ((J g l ∪ E₁ l w) ×ˢ E₁ l w).indicator (fun _ => -1) v
  C : B.C v-A.C v=
    (J g l ×ˢ J g l).indicator (fun z => 1-T.C z) v +
    (J g l ×ˢ Strip.band g).indicator (fun z => T.Y z.1) v +
    (E₁ l w ×ˢ (J g l ∪ Strip.band g)).indicator (fun _ => 1) v

variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

lemma from_middle {x y z:I} (h₁ : h (x,y,z) = true) : W h x y z=1 := W_true h₁
lemma bitEq {x y z:I} : W h x y z=1 ↔ h (x,y,z)=true := by
  by_cases hn : h (x,y,z)=true
  · exact iff_of_true (W_true hn) hn
  exact iff_of_false (by rw [W_false hn];norm_num) hn

include a b c
theorem basis (hw : σ l<w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ z:I, z∈E₁ l w → ∀ᵐ v:Pair, Basis g l w (orig h c.blocks.meas z) v := by
  have hs := shell_pins a b c hw hu
  have hh := a.term.sel.orient
  have hq := (child_gap a c.blocks).1
  have hb : ∀ᵐ i,Last p l w i := by
    filter_upwards [hu,volume.ae_ne w,c.blocks.blocks.interior,c.blocks.blocks.above_edge hw hu]
      with i hi hn hv ht
    exact ⟨hn,fun h => hi h.1 h.2,fun h => ⟨(ht h).1,(hv (hw.trans h)).2.2.1⟩⟩
  filter_upwards [before hs,amidst hs,after hs,hb,amidst c.blocks.wing] with z hl hc hr hz hw' he
  filter_upwards [hl,hc,hr,hw',measurePreserving_fst.quasiMeasurePreserving.ae hb,
    measurePreserving_snd.quasiMeasurePreserving.ae hb,
    measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
    measurePreserving_snd.quasiMeasurePreserving.ae (zone g l)]
    with v hl hc hr hw' hx hy hv hv'
  have hu : lowerCut g < z := hq.trans he.1
  have hx' (h : v.1∈J g l ∪ E₁ l w) : v.1∈Ioo (lowerCut g) w :=
    h.elim (fun h => ⟨h.1,h.2.trans hw⟩) (fun h => ⟨hq.trans h.1,h.2⟩)
  refine ⟨?_,?_,?_,?_⟩
  · intro hm
    change W h z v.1 v.2=1 ↔ _
    rw [bitEq]
    have ht := hm.elim (fun h => hh.trans_lt h.1) And.left
    refine ⟨fun h => ?_,fun h => hm.elim (fun k => hl.early he.1 k h) (fun k => hl.upper he.1 k h)⟩
    rcases hv' with y|y|y|y
    · exact (hl.last ht y h).elim
    · exact y.1
    · exact hh.trans_lt y.1
    exact hh.trans_lt (hq.trans y)
  · intro hm
    change W h v.1 v.2 z=1 ↔ _
    rw [bitEq]
    have ht := hm.elim And.left (fun h => hq.trans h.1)
    have h' (h₀ : lowerCut g<v.1) : h (v.1,v.2,z)=true := by
      rcases hm with hi|hi
      · exact hr.late h₀ hi he.1
      by_contra hn
      have hh := ((hr.P h₀ hi.1 hu).mp hn).2
      rw [(hy.base hi).1] at hh
      exact he.1.not_gt hh
    refine ⟨fun h => ?_,h'⟩
    rcases hv with x|x|x|x
    · exact (hr.stop (x.trans_le hh) ht h).elim
    · exact (hr.stop x.2 ht h).elim
    · exact x.1
    exact hq.trans x
  · intro hm
    change W h v.1 z v.2=1 ↔ _
    rw [bitEq]
    have ht := hx' hm
    rcases hv' with y|y|y|y
    · exact iff_of_false (hc.last (hh.trans_lt hu) y) (y.trans_le (hh.trans hq.le)).not_gt
    · exact iff_of_false (hc.wing ht he.1 y) (y.2.trans hq).not_gt
    · have h' := hc.P ht.1 he.1 y.1
      rw [(hz.base he).1,(hz.base he).2] at h'
      exact iff_of_false (h'.mpr ⟨ht.2,y.2⟩) y.2.not_gt
    have h' := hc.P ht.1 he.1 (hq.trans y)
    rw [(hz.base he).1] at h'
    exact iff_of_true (of_not_not fun h => y.not_gt (h'.mp h).2) y
  intro hm
  change W h v.1 z v.2=1 ↔ _
  rw [bitEq]
  rcases hv with x|x|x|x
  · exact iff_of_false (hc.stop (x.trans_le hh) hu) ((x.trans_le hh).trans (hq.trans hw)).not_gt
  · exact iff_of_false (hc.stop x.2 hu) (x.2.trans (hq.trans hw)).not_gt
  · have hh' : v.1<w := x.2.trans hw
    rcases hm with y|y
    · have h' := hc.P x.1 he.1 y.1
      rw [(hz.base he).1,(hz.base he).2] at h'
      exact iff_of_false (h'.mpr ⟨hh',y.2⟩) hh'.not_gt
    exact iff_of_false (hc.wing ⟨x.1,hh'⟩ he.1 y) hh'.not_gt
  rcases hm with y|y
  · have h' := hc.P (hq.trans x) he.1 y.1
    rw [(hz.base he).1,(hz.base he).2,and_iff_left y.2] at h'
    exact not_iff_not.mp (h'.trans ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) hx.neq⟩)
  rw [hw' (hq.trans x) hu y.1 y.2 (.inl x),and_iff_right x]
  rcases lt_or_gt_of_ne hx.neq with h|h
  · rw [(hx.base ⟨x,h⟩).1]
    exact iff_of_false he.1.not_gt h.not_gt
  exact iff_of_true (he.2.trans_le (hx.above h).1) h

#print axioms basis
end Colouring.Continuum.Residual.Arms.Swap
