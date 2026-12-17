module

public import StrictResetEntry

@[expose] public section


/-! A09. Monotone propagation from witnesses. We use only strict interior ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


lemma choose_rank {P : I → Prop} (h : i<j) (hp : ∀ᵐ x, P x) :
    ∃ x:I, i<x ∧ x<j ∧ P x :=
  regular_between i.2.1 h j.2.2 hp

lemma Zone.clean_between (z : Zone f g l) (hx : q g+0.008 < (x:ℝ))
    {P : I → Prop} (hp : ∀ᵐ x, P x) :
    ∃ y:I, q g+0.008 < (y:ℝ) ∧ y<x ∧ y<σ l ∧ P y := by
  obtain ⟨y,hy,hy',hy''⟩ := regular_between
    (show 0≤q g+0.008 by linarith only [show 0≤q g from (lowerCut _).2.1])
    (lt_min hx z.deep) (min_le_of_left_le x.2.2) hp
  exact ⟨y,hy,(lt_min_iff.mp hy').1,(lt_min_iff.mp hy').2,hy''⟩

lemma Zone.clean_high (z : Zone f g l) (hx : σ (lowerCut (flipOuter g)) ≤ x) :
    q g+0.008 < (x:ℝ) := z.head.trans_le hx

def Safe (g : Rule) (w j : I) := ∀ x:I, q g+0.008<(x:ℝ) → ∀ y:I, lowerCut g<y → y<w →
    g (x,y,j)=true

theorem Prefix.cover (b : Prefix f g h l p) (a : Endpoint f g e X s m) (z : Zone f g l) :
    ∀ᵐ v:Pair, lowerCut g<v.1 → v.1<σ l → lowerCut g<v.2 → v.2<σ l →
    (∀ x:I, q g+0.008<(x:ℝ) → g (x,v.1,v.2)=true) → 1-q g-0.008 ≤ N h v.1 v.2 := by
  let c:I := ⟨q g+0.008,by linarith only [show 0≤q g from (lowerCut _).2.1],
    z.deep.le.trans (σ l).2.2⟩
  filter_upwards [ae_before b.residual,ae_before (b.upper_pin a)] with v hr hu hi hi' hj hj' ha
  have he : Ioi c ≤ᵐ[volume] inc h v.1 v.2 := by
    filter_upwards [hr,hu,volume.ae_ne (σ l)] with x hx hx' hn hc
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hx h hi' hj').trans (ha _ hc)
    exact hx' h hi hi' hj
  have hh := len_ae he
  rw [length,show (c:ℝ)=q g+0.008 from rfl,← sub_sub] at hh
  exact hh

theorem Prefix.covered (b : Prefix f g h l p) (a : Endpoint f g e X s m) (z : Zone f g l) :
    ∀ᵐ i:I, lowerCut g < i → i<σ l → ∀ w:I, w≤σ l → Safe g w i →
      Covered h (lowerCut g) w i := by
  filter_upwards [ae_rev (b.cover a z)] with i hi hiq hil v hv ha
  filter_upwards [hi] with x hx hxq hxv
  exact hx hxq (hxv.trans_le hv) hiq hil (fun y hy => ha y hy x hxq hxv)

theorem Entry.promote (c : Entry f g h l i j) (z : Zone f g l) (ha : Alternating g)
    {x₀ : I} (hb : g (x₀,i,j)=true)
    (hw : w≤σ l) (hw' : Covered h (lowerCut g) w i)
    (he : (σ l:ℝ)-w < 0.001*((σ l:ℝ)-x₀)) :
    D h i j<t g ∧ ∀ x:I, q g+0.008<(x:ℝ) → g (x,i,j)=true := by
  have hn : 1-(x₀:ℝ) ≤ N h i j := by
    rw [← length]
    refine len_ae (show Ioi x₀ ≤ᵐ[volume] inc h i j from ?_)
    filter_upwards [c.same,c.free,volume.ae_ne (σ l)] with x hx hx' hu hx₀
    rcases lt_or_gt_of_ne hu with h|h
    · exact (hx h).trans (Bool.le_iff_imp.mp (ha (le_of_lt (show x₀<x from hx₀)) le_rfl le_rfl) hb)
    exact hx'.1 h
  have hd := c.low w hw hw' (by linarith only [he,hn,show (σ l:ℝ)=1-(l:ℝ) from rfl])
  refine ⟨hd,fun x hx => ?_⟩
  obtain ⟨y,hy,hy',hy'',h₁,h₂⟩ := z.clean_between hx (c.same.and (c.clean hd))
  exact Bool.le_iff_imp.mp (ha hy'.le le_rfl le_rfl) ((h₁ hy'').symm.trans (h₂ hy))

#print axioms Entry.promote

end Colouring.Continuum.Strip
