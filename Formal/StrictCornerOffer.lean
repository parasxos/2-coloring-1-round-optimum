module

public import StrictCornerLeft
public import TreeTransportFinal

@[expose] public section


/-! W09. A spectator trial bounds the parent adjacent kernel, with the full band charge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

def specIn (g:Rule) (l x:I) := {z | z∈J g l ∧ outDeg g (z,x)≤l}
def specOut (g:Rule) (l y:I) := {z | z∈J g l ∧ inDeg g (y,z)≤l}
abbrev high (g:Rule) := Ioi (lowerCut g)
def offerIn (g:Rule) (l x:I) := high g \ specIn g l x
def offerOut (g:Rule) (l y:I) := high g \ specOut g l y
def levyL (g h:Rule) (x:I) := ∫ z in high g, N h z x
def levyR (g h:Rule) (y:I) := ∫ z in high g, D h y z
def commonK (g h:Rule) (x y:I) := 1-(q g)^2-levyL g h x-levyR g h y
def contract (g:Rule) (l x y:I) :=
  price g*(kLength g l x+P₀ g l y)-kLength g l x*P₀ g l y+Large.gap g*P₀ g l y

lemma specIn_meas (hg:Measurable g) (l x:I) : MeasurableSet (specIn g l x) :=
  measurableSet_Ioo.inter ((measurableSet_le (outDeg_meas hg) measurable_const).preimage
    (measurable_id.prodMk measurable_const))
lemma specOut_meas (hg:Measurable g) (l y:I) : MeasurableSet (specOut g l y) :=
  measurableSet_Ioo.inter ((measurableSet_le (inDeg_meas hg) measurable_const).preimage
    (measurable_const.prodMk measurable_id))

lemma specIn_mass (hg:Measurable g) (l x:I) : volume.real (specIn g l x)=kLength g l x := by
  let S: Set I := {z|outDeg g (z,x)≤l}
  have hs : MeasurableSet S := (measurableSet_le (outDeg_meas hg) measurable_const).preimage
    (measurable_id.prodMk measurable_const)
  change volume.real (J g l∩S)=∫ z in J g l,S.indicator (1:I→ℝ) z
  rw [integral_indicator_one hs,measureReal_def,measureReal_def,Measure.restrict_apply hs,inter_comm]
lemma specOut_mass (hg:Measurable g) (l y:I) : volume.real (specOut g l y)=P₀ g l y := by
  let S: Set I := {z|inDeg g (y,z)≤l}
  have hs : MeasurableSet S := (measurableSet_le (inDeg_meas hg) measurable_const).preimage
    (measurable_const.prodMk measurable_id)
  change volume.real (J g l∩S)=∫ z in J g l,S.indicator (1:I→ℝ) z
  rw [integral_indicator_one hs,measureReal_def,measureReal_def,Measure.restrict_apply hs,inter_comm]

include a b c d
theorem spectator_charges :
    (∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (outDeg g v≤l→N h v.1 v.2=1-q g) ∧ (inDeg g v≤l→D h v.1 v.2=1-t g)) := by
  filter_upwards [cut_in a b c d,cut_out a b c d,Swap.inner_degrees a b c d,
    A_mass a b c d] with v hi ho he ha hx hy
  constructor
  · intro hm
    have hu := (ho hx hy).2
    rw [outgoingTrace,indicator_of_mem (show v∈{u|outDeg g u≤l} from hm),Pi.one_apply] at hu
    rw [(he hx hy).1,hu.resolve_left one_ne_zero,sub_zero]
  intro hm
  have hu := (hi hx hy).2
  rw [incomingTrace,indicator_of_mem (show v∈{u|inDeg g u≤l} from hm),Pi.one_apply] at hu
  rw [(he hx hy).2,hu.resolve_left one_ne_zero,ha hx hy,incomingTrace,
    indicator_of_mem (show v∈{u|inDeg g u≤l} from hm),Pi.one_apply,Large.gap]
  ring

theorem offer :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      pay h v.1 v.2 (offerIn g l v.1) (offerOut g l v.2) =
        commonK g h v.1 v.2 + contract g l v.1 v.2 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (spectator_charges a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (spectator_charges a b c d))]
    with v he hh hx hy
  have hi := specIn_meas a.flat.meas l v.1
  have ho := specOut_meas a.flat.meas l v.2
  have h₁ : specIn g l v.1 ⊆ high g := fun _ h => h.1.1
  have h₂ : specOut g l v.2 ⊆ high g := fun _ h => h.1.1
  have hn : (∫ z in specIn g l v.1,N h z v.1)=kLength g l v.1*(1-q g) := by
    rw [←specIn_mass a.flat.meas,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_ae hi
    filter_upwards [he] with z hz hm
    exact (hz hm.1 hx).1 hm.2
  have hd : (∫ z in specOut g l v.2,D h v.2 z)=P₀ g l v.2*(1-t g) := by
    rw [←specOut_mass a.flat.meas,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_ae ho
    filter_upwards [hh] with z hz hm
    exact (hz hy hm.1).2 hm.2
  have hm : volume.real (high g) = 1-q g := length _
  rw [pay,offerIn,offerOut,measureReal_sdiff (μ:=volume) h₁ hi,measureReal_sdiff (μ:=volume) h₂ ho,hm,
    specIn_mass a.flat.meas,specOut_mass a.flat.meas,
    setIntegral_sdiff hi (n_int c.blocks.meas _).integrableOn h₁,
    setIntegral_sdiff ho (d_int c.blocks.meas _).integrableOn h₂,hn,hd,
    commonK,levyL,levyR,contract,Swap.one_price,Large.gap]
  ring

theorem contract_le :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      commonK g h v.1 v.2 + contract g l v.1 v.2 ≤ K h v.1 v.2 := by
  have he := ResetData.response c.blocks.meas c.blocks.opt
    (fun p=>offerIn g l p.1) (fun p=>offerOut g l p.2)
    ((measurableSet_Ioi.preimage measurable_snd).diff ((measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_le (outDeg_meas a.flat.meas) measurable_const).preimage
        (measurable_snd.prodMk measurable_fst.fst))))
    ((measurableSet_Ioi.preimage measurable_snd).diff ((measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_le (inDeg_meas a.flat.meas) measurable_const).preimage
        (measurable_fst.snd.prodMk measurable_snd))))
  filter_upwards [he,offer a b c d] with v hv ho hx hy
  exact (ho hx hy).symm.le.trans hv

#print axioms contract_le


end Colouring.Continuum.Residual.Arms
