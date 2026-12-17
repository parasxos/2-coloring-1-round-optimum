module

public import SharpMatchPrice
public import StrictReachFinal

@[expose] public section


/-! K05. Endpoint pins and strict response on the upper interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

/-- Analytic data used at all subsequent matching shells. -/
structure Source (g:Rule) (r:I) : Prop where
  pins : Pins g r
  mid : 2*q g < 1+(r:ℝ)
  cap : ∃ ρ:ℝ, 0<ρ ∧ ∀ᵐ x:I,x<lowerCut g  →  WeightedLayer.rise g x≤ coreK g r-ρ
  low : ∃ π:ℝ, 0≤π ∧ WeightedLayer.LowTest g r π

def cEdge (g:Rule) (r:I) : I := ⟨min (max (1+(r:ℝ)-t g) 0) 1, by
    exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩⟩
variable (d:Source g r)
include d
lemma Source.positive : 0<coreK g r := by
  unfold coreK
  linarith only [d.mid,show t g<q g from d.pins.order]
lemma Source.edge : (cEdge g r:ℝ)=1+(r:ℝ)-t g := by
  have ht:t g>(r:ℝ):=d.pins.state.right
  have hp:=d.positive
  unfold coreK at hp
  change min (max _ _) _ = _
  rw [max_eq_left (by linarith only [hp,show 0≤q g from (lowerCut _).2.1] : 0≤1+(r:ℝ)-t g),
    min_eq_left (by linarith only [ht])]
lemma Source.qedge : lowerCut g<cEdge g r := by
  change q g < (cEdge g r:ℝ)
  rw [d.edge]
  have hp:=d.positive
  unfold coreK at hp
  linarith
lemma Source.mass : volume.real (Strip.band g)=q g-t g := massIoo d.pins.order.le

lemma Source.bound (hx:x<lowerCut g) : upperTrace g x<cEdge g r := by
  obtain ⟨ρ,hρ,h⟩:=d.cap
  obtain ⟨y,h₁,h₂,he⟩:=choose_rank hx h
  have hh:=he h₂
  unfold WeightedLayer.rise coreK at hh
  refine ((upperTrace_mono d.pins.state.alt) h₁.le).trans_lt ?_
  change (upperTrace g y:ℝ)<(cEdge g r:ℝ)
  rw [d.edge]
  linarith only [hh,hρ]

lemma Source.high : ∀ᵐ v:T,cEdge g r<v.1  →  v.2.1<lowerCut g  →  lowerCut g<v.2.2  →  g v=true := by
  have a:=d.pins.state
  have he:∀ᵐ v:T,v.1≤v.2.1 → v.2.2≤v.2.1 → (v.1:ℝ)+v.2.2<1+(r:ℝ) → g v≠true := by
    filter_upwards [show ∀ᵐ v:T,_ from a.sign] with v hv h₁ h₂ h₃ h₄
    have hu:incident g v≤1-(r:ℝ):=hv.mp h₄
    linarith only [hu,peak_cost a.alt h₁ h₂ h₄,h₃]
  let b:I:=⟨1+(r:ℝ)-q g, by
    exact ⟨by linarith only [d.mid,r.2.1],by linarith only [show (r:ℝ)<q g from a.left]⟩⟩
  have hb : b≤ cEdge g r := by
    change 1+(r:ℝ)-q g≤(cEdge g r:ℝ)
    rw [d.edge]
    exact sub_le_sub_left (show t g≤q g from d.pins.order.le) _
  filter_upwards [at_first (ae_before he),show ∀ᵐ v:T,_ from a.sign,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_after he)]
    with v hn hv ht hx hy hz
  have hu : N g v.1 v.2.1 ≤ q g-r := by
    have hh : {x|g (x,v.1,v.2.1)=true} ≤ᵐ[volume] Ioi b := by
      filter_upwards [hn] with x he hh
      by_contra ht
      have hh' : x≤b:=le_of_not_gt ht
      exact he ((hh'.trans hb).trans hx.le) (hy.trans (d.qedge.trans hx)).le
        (by linarith only [show (x:ℝ)≤1+(r:ℝ)-q g from hh',show (v.2.1:ℝ)<q g from hy]) hh
    refine (len_ae hh).trans_eq ?_
    rw [ResetData.length]
    change 1-(1+(r:ℝ)-q g) = _
    ring
  have hd : D g v.2.1 v.2.2 ≤ 1-q g := by
    rw [q,← ResetData.length]
    apply len_ae
    filter_upwards [ht] with x he hh
    by_contra hh'
    have h' : x≤lowerCut g:=le_of_not_gt hh'
    exact he (hy.trans hz).le (h'.trans hz.le)
      (by linarith only [d.mid,show (x:ℝ)≤q g from h',show (v.2.1:ℝ)<q g from hy]) hh
  apply hv.mpr
  change N g v.1 v.2.1 + D g v.2.1 v.2.2 ≤ 1-(r:ℝ)
  linarith only [hu,hd]

#print axioms Source.high

end Colouring.Continuum.Residual.Arms.Step


