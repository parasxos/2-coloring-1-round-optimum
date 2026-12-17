module

public import TreeStripBase
public import TreeStripEarly
public import TreeStripExtension
public import TreeSpikeFinish

@[expose] public section


/-! A09. A final step may overshoot the target before the spacing
comparison is made. Every continued step increases the depth by b,
so finitely many applications force the triangular floor. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

theorem Layer.triangle_ext (c : Layer f g h l β) (b : Prefix f g h l p)
    (a : Endpoint f g e X s m) (hh : spikeTarget f ≤ (β:ℝ)) :
    SpikeTriangle g (Layer.extendRule g h l β) (spikeTarget f) := by
  filter_upwards [c.cube_ext b a,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_fst.quasiMeasurePreserving.ae b.blocks.interior)]
    with v hc hi hx hy hz ht
  have hx' : lowerCut g < v.1 := (show q g < (v.1:ℝ) from by linarith only [hx])
  have ht' : σ β < v.2.2 := (show 1-(β:ℝ) < (v.2.2:ℝ) from by linarith only [ht,hh])
  by_contra hb
  obtain ⟨hl,_,hw⟩ := (hc hx' hy (hy.trans hz) (.inr (.inr ht'))).mp hb
  have hu : (p.push l β).lo v.2.1 < v.2.1 := by
    by_cases h' : σ l < v.2.1
    · simpa only [Blocks.push,ite_eq_left h'] using (hi h').2.1
    simpa only [Blocks.push,ite_eq_right h'] using hl
  exact hz.not_gt (hw.trans hu)

def Extension (f g : Rule) : Prop :=
  ∀ {h l p}, Prefix f g h l p → (l:ℝ) < spikeTarget f →
    SpikeTriangle g h (spikeTarget f) ∨ ∃ β, Layer f g h l β

def Spacing (f g : Rule) : Prop :=
  ∀ {h l p β}, Prefix f g h l p → (l:ℝ) < spikeTarget f →
    Layer f g h l β → (β:ℝ) < spikeTarget f → (β:ℝ)-l=bCut f

theorem impossible (a : Endpoint f g e X s m) (hB : 0 < area (flipOuter f))
    (hstep : Extension f g) (hspace : Spacing f g) : False := by
  have hb : 0 < bCut f := a.active.bpos
  have hex : ∀ n : ℕ, ∃ l p h, Prefix f g h l p ∧ (n:ℝ)*bCut f ≤ (l:ℝ) := by
    intro n
    induction n with
    | zero => exact ⟨_,_,_,Base.initial a,by rw [Nat.cast_zero,zero_mul]; exact hb.le⟩
    | succ n ih =>
      obtain ⟨l,p,h,b,h₁⟩ := ih
      have hl : (l:ℝ) < spikeTarget f := lt_of_not_ge (fun he =>
        a.triangle_impossible hB b.toSpikeReset (b.triangle a he))
      rcases hstep b hl with hT|⟨β,c⟩
      · exact (a.triangle_impossible hB b.toSpikeReset hT).elim
      have hh : (β:ℝ) < spikeTarget f := lt_of_not_ge (fun he =>
        a.triangle_impossible hB (c.reset b a) (c.triangle_ext b a he))
      have he := hspace b hl c hh
      refine ⟨_,_,_,c.extend b a he,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [he,h₁]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/bCut f)
  obtain ⟨l,_,_,_,hl⟩ := hex n
  exact ((div_lt_iff₀ hb).mp hn).not_ge (hl.trans l.2.2)

#print axioms impossible
end Colouring.Continuum.Strip
