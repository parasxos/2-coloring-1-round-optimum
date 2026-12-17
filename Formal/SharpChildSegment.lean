module

public import TreeSegment
public import StrictCornerCap

@[expose] public section


/-! W13. Transfer the terminal inequalities from central length
units to the normalized residual law used by the ordered trials. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip Residual.Localize.Child
variable {f:Rule} {r:I} {z c F J A B ρ π d T:ℝ}

theorem segment_of_caps (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hp:Pinned f r) (hp':Pinned (flipOuter f) r) (hr:0<r)
    (hj:Stem f r) (hk:Stem (flipOuter f) r)
    (hn:volume {p|threshold f p=1}≠0) (hqt:q f+t f<1)
    (hi:HighTest f r) (ho:LowTest f r T) (hT:0≤T)
    (hd:0<d) (hz:d*(1-(r:ℝ))=1-z) (hc:d*(r:ℝ)=c)
    (hF:d*(t f-r)=F) (hJ:d*(q f-r)=J) (hB:d^2*total (flipOuter f)=B)
    (hρ:0<ρ) (hπ:d^2*T=π)
    (hb:∀ᵐ x:I,x<lowerCut f → d*rise f x≤K z F J-ρ)
    (hb':∀ᵐ x:I,x<lowerCut (flipOuter f) → d*rise (flipOuter f) x≤K z F J)
    (h₁:F<d*plateauLength f)
    (w:EndpointCaps z c F J A B (K z F J-(d*plateauLength f-F))
      (J-d*plateauLength (flipOuter f)) ρ π) :
    ∃ δ Q:ℝ, Segment f r δ Q ∧ Q<1+(r:ℝ)-t f := by
  let δ := q f-t f+(plateauCut f-q f)+total (flipOuter f)/(plateauLength f-(t f-r))
  let η := ρ/d
  let Q := 1+(r:ℝ)-t f-η
  have hL : q f≤upperCut f := upper_start hf ha hs hr hp
  have hR : t f≤upperCut (flipOuter f) := upper_start (flipOuter_meas hf)
    (flipOuter_alt ha) hs.flip hr hp'
  have hg : r<lowerCut f := show (r:ℝ)<q f from
    sub_pos.mp (pos_of_mul_pos_right (hJ.trans_gt w.shift.jp) hd.le)
  have hg' : r<lowerCut (flipOuter f) := show (r:ℝ)<t f from
    sub_pos.mp (pos_of_mul_pos_right (hF.trans_gt w.shift.fp) hd.le)
  have hu : t f-r<plateauLength f :=
    lt_of_mul_lt_mul_left (hF.trans_lt h₁) hd.le
  have hl : 0<η := div_pos hρ hd
  have he : d*η=ρ := mul_div_cancel₀ _ hd.ne'
  have hK : d*(1+(r:ℝ)-q f-t f)=K z F J := by unfold K;linarith only [hz,hF,hJ]
  have hw : d*δ=J-F+(K z F J-(d*plateauLength f-F))+
      B/(K z F J-(K z F J-(d*plateauLength f-F))) := by
    rw [sub_sub_cancel,← hB,← hF]
    unfold δ
    have hh : d^2*total (flipOuter f)/(d*plateauLength f-d*(t f-r)) =
        d*(total (flipOuter f)/(plateauLength f-(t f-r))) := by
      have hh := sub_pos.mpr hu
      rw [←mul_sub d (plateauLength f) (t f-r)]
      field_simp
    rw [hh]
    unfold plateauLength
    unfold K;linarith only [hz,hJ,hF]
  have hδ : plateauLength (flipOuter f)≤δ := by
    apply le_of_mul_le_mul_left _ hd
    rw [hw]
    linarith only [w.shift.column]
  have hshort : δ<q f-r := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [hw,hJ]
    linarith only [w.left]
  have hlow : δ<t f-r+η := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [hw,mul_add,hF,he]
    exact w.low
  have hx : ∀ᵐ x:I,x<lowerCut f → rise f x≤1+(r:ℝ)-q f-t f-η := by
    filter_upwards [hb] with x hx h'
    apply le_of_mul_le_mul_left _ hd
    rw [mul_sub,hK,he]
    exact hx h'
  have hcap : q f≤Q := by
    obtain ⟨x,hx,hx',he⟩ := choose_rank (hr.trans hg) hx
    unfold Q
    linarith only [he hx',rise_pos f hx]
  have hroom : Q<1-δ := by unfold Q;linarith only [hlow]
  have hroom' : t f<1-δ := by linarith only [hshort,hqt,r.2.1]
  have hfr : d*(t f-r-total (flipOuter f)/η)=F-B/ρ := by
    rw [mul_sub,hF,←hB,←he]
    field_simp
  have he' : (q f-r)*δ<q f*(t f-r-total (flipOuter f)/η)+T := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
    rw [show d^2*((q f-r)*δ)=d*(q f-r)*(d*δ) by ring,hw,hJ,mul_add (d^2),hπ,
      show d^2*(q f*(t f-r-total (flipOuter f)/η))=
        d*q f*(d*(t f-r-total (flipOuter f)/η)) by ring,hfr,
      show d*q f=J+c by linarith only [hJ,hc]]
    exact w.pay
  have hl' : 0<t f-r-total (flipOuter f)/η := pos_of_mul_pos_right
    (hfr.trans_gt w.positive) hd.le
  have hq : q f<plateauCut (flipOuter f) := by unfold plateauLength at hδ;linarith only [hcap,hroom,hδ]
  refine ⟨δ,Q,?_,sub_lt_self _ hl⟩
  refine ⟨hf,ha,hs,hj,hk,hr,hg,hg',hn,hL,hR,hu,hδ,hshort,hcap,hroom,hroom',?_,?_,
    low_edge hf ha hs hp hp' hr hg hg' hx (by linarith only [hqt,r.2.1]) hl' hT hl hδ hshort
      hlow he' ho,second_edge hf ha hs hL hR hq.le hu hi hg hg'⟩
  · filter_upwards [hx] with x hh h'
    have hh' := hh h'
    unfold Q
    unfold rise at hh'
    linarith only [hh']
  filter_upwards [hb'] with x hh h'
  have hh' := le_of_mul_le_mul_left ((hh h').trans_eq hK.symm) hd
  change (upperTrace (flipOuter f) x:ℝ)-t f ≤ _ at hh'
  linarith only [hh',hshort]

#print axioms segment_of_caps
end Colouring.Continuum.WeightedLayer
