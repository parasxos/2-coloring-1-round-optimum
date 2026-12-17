module

public import SharpChildSegment

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem raw_low (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    (∀ᵐ x:I,x<lowerCut (residual g l) → dil g l*WeightedLayer.rise (residual g l) x≤
      K (z g) (leftWidth g l-z g) (rightWidth g l)-y g l) ∧
    (∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) → dil g l*WeightedLayer.rise (flipOuter (residual g l)) x≤
      K (z g) (leftWidth g l-z g) (rightWidth g l)-y g l*rightWidth g l/(rightWidth g l+z g)) := by
  have hq := (child_gap a c.blocks).1
  have d := regime a b c
  have hu := upos a.term.sel
  have hk : K (z g) (leftWidth g l-z g) (rightWidth g l)=K₀ g l/u g := by
    unfold K z leftWidth rightWidth i₀ j₀ K₀ Euler.rawK
    field_simp
    ring
  have hv : y g l*rightWidth g l/(rightWidth g l+z g)=
      (height g l*(β g l-height g l-Large.gap g)/(β g l-height g l))/u g := by
    unfold y rightWidth z j₀
    rw [←add_div,sub_add_cancel]
    field_simp
  rw [hk,hv]
  constructor
  · filter_upwards [ι_mem hq,ι_ae hq (arm_gaps a b c).2,rise_axis a b c d hr] with x hx hw he hy
    have hh := hw ((ι_H (r:=lowerCut (residual g l)) hq (cuts a b c d).1 hx).mpr hy)
    rw [he.1 hy] at hh
    rw [dil,div_mul_eq_mul_div,y,←sub_div]
    exact div_le_div_of_nonneg_right hh hu.le
  filter_upwards [ι_mem hq,ι_ae hq (arm_gap_exact a b c),rise_axis a b c d hr] with x hx hw he hy
  have hh := hw ((ι_H (r:=lowerCut (flipOuter (residual g l))) hq (cuts a b c d).2 hx).mpr hy)
  rw [he.2 hy] at hh
  rw [dil,div_mul_eq_mul_div,←sub_div]
  exact div_le_div_of_nonneg_right hh hu.le

theorem forward_segment (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) (hf:leftWidth g l-z g<projL g l)
    (hx:forwardCaps g l) : ∃δ Q:ℝ, Segment (residual g l) r δ Q ∧ Q<1+(r:ℝ)-t (residual g l) := by
  have ht := transport_at a b c hp hr
  have he := parameters a b c
  have hl : 0<Strip.L g l := sub_pos.mpr (child_gap a c.blocks).1
  have hu := upos a.term.sel
  have hd : 0<dil g l := div_pos hl hu
  obtain ⟨hl',hu',hz⟩ := shifted a b c hr
  have hc : dil g l*(r:ℝ)=y g l+z g := by rw [dil,div_mul_eq_mul_div,hr,cRank,add_div]
  have hρ := div_pos (mul_pos he.hp he.jp) (add_pos he.jp he.zp)
  refine segment_of_caps ht.meas ht.alt ht.response ht.pin ht.pin' hp
    (stem_forward a b c hr) (stem_reverse a b c hr) hn (cut_sum a b c)
    (high_test a b c hr) (low_test a b c hr)
    (div_nonneg (mul_nonneg (d_pos a c).le (regime a b c).phase.pos.le) (sq_nonneg _))
    hd hz hc hl' hu' (rise_lengths a b c hp hr).2 he.hp ?_ (raw_low a b c hr).1 ?_ hf hx
  · unfold y z dil cRank
    field_simp
  filter_upwards [(raw_low a b c hr).2] with x hx hy
  exact (hx hy).trans (sub_le_self _ hρ.le)

theorem reverse_segment (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) (hf:rightWidth g l<projR g l)
    (hx:reverseCaps g l) : ∃δ Q:ℝ, Segment (flipOuter (residual g l)) r δ Q ∧ Q<1+(r:ℝ)-t (flipOuter (residual g l)) := by
  have ht := transport_at a b c hp hr
  have he := parameters a b c
  have hd : 0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  obtain ⟨hl',hu',hz⟩ := shifted a b c hr
  have hc : dil g l*(r:ℝ)=y g l+z g := by rw [dil,div_mul_eq_mul_div,hr,cRank,add_div]
  have hρ := div_pos (mul_pos he.hp he.jp) (add_pos he.jp he.zp)
  have hk : K (z g) (rightWidth g l) (leftWidth g l-z g)=
      K (z g) (leftWidth g l-z g) (rightWidth g l) := by unfold K;ring
  refine segment_of_caps (flipOuter_meas ht.meas) (flipOuter_alt ht.alt) ht.response.flip
    ht.pin' ht.pin hp (stem_reverse a b c hr) (stem_forward a b c hr) (flip_plateau_pos hn)
    ((add_comm _ _).trans_lt (cut_sum a b c)) (high_reverse a b c hr) (low_reverse a b c hr)
    le_rfl hd hz hc hu' hl' (rise_lengths a b c hp hr).1 hρ (mul_zero _) ?_ ?_ hf hx
  · rw [hk];exact (raw_low a b c hr).2
  rw [hk]
  filter_upwards [(raw_low a b c hr).1] with x hx hy
  exact (hx hy).trans (sub_le_self _ he.hp.le)

#print axioms forward_segment
#print axioms reverse_segment
end Colouring.Continuum.Residual.Arms.Swap
