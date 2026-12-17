module

public import StrictResetFull

@[expose] public section


/-! A09. Either the triangular floor holds already or a new layer admits an ordered reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace Split
variable (c : Split g l r) (z : Zone f g l) (a : Endpoint f g e X s m)
    (b : Prefix f g h l p)
include c z a b

theorem approach : ∀ᵐ j:I, j∈Ioo (lowerCut g) r → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo r (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε := by
  filter_upwards [ae_rev (b.entries a z)] with j he hj ε hε P hp
  have hh : q g < (σ l:ℝ) := (c.high z).trans c.stop
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hh (sub_lt_self _ hε))
  obtain ⟨hxq,hxe⟩ := max_lt_iff.mp hx
  let x₀:I := ⟨x,(lowerCut g).2.1.trans hxq.le,hx'.le.trans (σ l).2.2⟩
  have h₀ : ¬ ∀ i:I, lowerCut g < i → i<σ l → g (x₀,i,j)=true :=
    fun h => c.empty j hj.1 hj.2 ⟨x₀,hxq,hx',h⟩
  push Not at h₀
  obtain ⟨y,_,hy,hy'⟩ := h₀
  obtain ⟨i,hi,hi',he',hp'⟩ := choose_rank (max_lt c.stop hy) (he.and hp)
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  have e := he' (c.start.trans_lt hi₀) hi' hj.1 (hj.2.trans c.stop)
  have hn : N h i j ≤ 1-(x₀:ℝ) := by
    rw [← length]
    refine len_ae (show inc h i j ≤ᵐ[volume] Ioi x₀ from ?_)
    filter_upwards [e.same] with w hw hb
    by_contra! h
    have h' : w ≤ x₀ := le_of_not_gt h
    exact hy' (Bool.le_iff_imp.mp (a.flat.alt h' hi₁.le le_rfl) ((hw (h'.trans_lt hx')).symm.trans hb))
  exact ⟨i,⟨hi₀,hi'⟩,hp',hn.trans_lt (by change 1-x<_ ; linarith only [hxe])⟩

theorem layer {k : I} (hk : σ (firstLow f)<k) (hk' : k<σ l) (hn : ¬ Active g l r k) :
    Layer f g h l (σ r) := by
  have he : k ≤ r := le_of_not_gt fun h => hn (c.active z h hk')
  refine ⟨?_,?_,?_,?_⟩
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact c.stop
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hk.trans_le he
  · rw [unitInterval.symm_symm]
    exact c.cube z a b hk hk' hn
  · rw [unitInterval.symm_symm]
    exact c.approach z a b

end Split

theorem layer_or_triangle (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hB:0<area (flipOuter f)) (hl:(l:ℝ)<spikeTarget f) (ht : Tail g (rm f) l) :
    SpikeTriangle g h (spikeTarget f) ∨ ∃ β:I, Layer f g h l β := by
  have z := reset_zone a b hB hl
  obtain ⟨r,c⟩ := make_split a b z ht
  by_cases ha : ∀ j:I, σ (firstLow f)<j → j<σ l → Active g l r j
  · exact Or.inl (c.triangle z a b ha)
  push Not at ha
  obtain ⟨k,hk,hk',hn⟩ := ha
  exact Or.inr ⟨σ r,c.layer z a b hk hk' hn⟩

#print axioms layer_or_triangle

end Colouring.Continuum.Strip
