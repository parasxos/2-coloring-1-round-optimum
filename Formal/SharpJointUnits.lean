module

public import SharpJointScale

@[expose] public section


/-! W15 and W16. Interface between the true plateau on the residual
interval and the central units of the scalar comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h k:Rule} {l r:I} {rev:Bool} {P Q R F J b A B K:ℝ}

lemma Ready.with_width (d:Ready k r) (hp:0≤P)
    (hw:∀ᵐ w:I,lowerCut k<w → tailWidth k w≤P) :
    TerminalData k r (plateauRank k) (plateauRank (flipOuter k)) P :=
  { d.fit with
    nonneg := hp
    bound := hw.mono (fun _ hx h => hx h.1) }

structure Scale (g k:Rule) (l r:I) (Q R F J b A B K:ℝ) : Prop where
  up : 0<u g
  lp : 0<Strip.L g l
  c : dil g l*(r:ℝ)=y g l+z g
  left : dil g l*t k=R
  right : dil g l*q k=Q
  left' : dil g l*(t k-r)=F
  right' : dil g l*(q k-r)=J
  area : (dil g l)^2*WeightedLayer.total k=A
  dual : (dil g l)^2*WeightedLayer.total (flipOuter k)=B
  plate : dil g l*plateauLength (flipOuter k)=b
  width : dil g l*(1+(r:ℝ)-q k-t k)=K

namespace Scale
variable (s:Scale g k l r Q R F J b A B K)
include s

lemma dp : 0<dil g l := div_pos s.lp s.up

theorem displaced (ht:((data k r (plateauRank k) (plateauRank (flipOuter k)) (P/dil g l)).dilate
    (dil g l)).Valid) :
    0<b ∧ b<J ∧ K*(b-(Q-R))≤B+((P+b-J)/J)*A := by
  have hw:=ht.R3.2
  have hb:=ht.bp
  have hl:=ht.below
  simp only [Weighted.Top.K,Weighted.Top.ξ,Weighted.Top.D,Weighted.Top.j,Weighted.Top.dilate,
    data,mul_one,mul_div_cancel₀ _ s.dp.ne'] at hw hb hl
  have hp:dil g l*(1-(plateauRank (flipOuter k):ℝ))=b := s.plate
  rw [hp] at hw hb hl
  have hh:=s.width
  have hj:=s.right'
  rw [mul_sub] at hj
  rw [mul_sub,mul_sub,mul_add,mul_one] at hh
  rw [hj] at hl hw
  rw [hh,s.left,s.right,s.area,s.dual] at hw
  exact ⟨hb,hl,hw⟩

lemma ratio :
    dil g l*(Large.gap g/Strip.L g l+0.4*(r:ℝ))=z g+0.4*(y g l+z g) := by
  rw [mul_add,mul_left_comm _ (0.4:ℝ),s.c]
  have hl:=s.lp
  rw [dil,z]
  field_simp

lemma factors (rev:Bool) (P:ℝ) :
    dil g l*testX g k l r rev = Localize.Joint.X Q J b A K+
      (if rev then z g+0.4*(y g l+z g) else 0) ∧
    dil g l*testY g k l r rev (P/dil g l) = F+R-P+
      (if rev then 0 else z g+0.4*(y g l+z g)) := by
  have hh : dil g l*(2*WeightedLayer.total k/(1+(r:ℝ)-q k-t k))=2*A/K := by
    rw [←s.width,←s.area]
    rw [show 2*((dil g l)^2*WeightedLayer.total k)=dil g l*(dil g l*(2*WeightedLayer.total k)) by ring,
      mul_div_mul_left _ _ s.dp.ne',mul_div_assoc (dil g l)]
  constructor
  · rw [testX,mul_add,mul_sub,mul_sub,mul_add,s.right',s.right,s.plate,hh,Localize.Joint.X]
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_zero,s.ratio]
  rw [testY,mul_add,mul_sub,mul_add,s.left',s.left,mul_div_cancel₀ _ s.dp.ne']
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_zero,s.ratio]

lemma energy (f:Rule) :
    Lift.energy (1/u g) (u g) (Large.gap g) (Strip.L g l) (bCut f) (β g l)
      (Strip.L g l*q k) (Strip.L g l*t k) (Strip.L g l*plateauLength (flipOuter k))
      (A₀ g l) ((Strip.L g l)^2*WeightedLayer.total k) ((Strip.L g l)^2*WeightedLayer.total (flipOuter k))
      (Cubic.Q (1/u g) (Large.gap g/u g) (bCut f/u g)) =
    (u g)^2*Localize.Joint.value (1/u g) (z g) (y g l) (eCost f g) (β g l/u g) Q R b
      (costA g l) A B := by
  have he:=Lift.energy_scale (1/u g) (u g) (z g) (y g l) (eCost f g)
    (β g l/u g) Q R b (costA g l) A B s.up
  rw [←s.right,←s.left,←s.plate,←s.area,←s.dual] at he ⊢
  have hd : u g*dil g l=Strip.L g l := mul_div_cancel₀ _ s.up.ne'
  have ha : u g*(1+y g l)=Strip.L g l := by
    rw [mul_add,mul_one,y,mul_div_cancel₀ _ s.up.ne',height_id]
  have hh : (u g)^2*(dil g l)^2=(Strip.L g l)^2 := by rw [←mul_pow,hd]
  rw [ha,mul_div_cancel₀ _ s.up.ne',←mul_assoc (u g) (dil g l),hd,
    ←mul_assoc (u g) (dil g l),hd,←mul_assoc (u g) (dil g l),hd,
    ←mul_assoc ((u g)^2) ((dil g l)^2),hh,←mul_assoc ((u g)^2) ((dil g l)^2),hh] at he
  rw [costA,mul_div_cancel₀ _ (pow_pos s.up 2).ne',z,eCost,mul_div_cancel₀ _ s.up.ne',
    mul_div_cancel₀ _ s.up.ne'] at he
  exact he

theorem test (rev:Bool) (hw:∀ᵐ w:I,lowerCut k<w → tailWidth k w≤P/dil g l)
    (hg:ShortGap k r) (hr:Ready k r)
    (HX:ℝ) (HY:ℝ)
    (hx : dil g l*testX g k l r rev = HX)
    (hy : dil g l*testY g k l r rev (P/dil g l) = HY)
    (hpay:0<HX ∧ 0<HY ∧ Localize.Joint.value (1/u g) (z g) (y g l) (eCost f g)
      (β g l/u g) Q R b (costA g l) A B < HX*HY) :
    Test f g k l r rev (P/dil g l) := by
  refine ⟨hw,hg,hr,⟨pos_of_mul_pos_right (hx.trans_gt hpay.1) s.dp.le,
    pos_of_mul_pos_right (hy.trans_gt hpay.2.1) s.dp.le⟩,?_⟩
  rw [s.energy f]
  refine (mul_lt_mul_of_pos_left hpay.2.2 (sq_pos_of_pos s.up)).trans_eq ?_
  rw [←hx,←hy,show (Strip.L g l)^2=(u g)^2*(dil g l)^2 by
    rw [←mul_pow,dil,mul_div_cancel₀ _ s.up.ne']]
  ring

#print axioms test
#print axioms energy
#print axioms displaced
#print axioms factors
end Scale
end Colouring.Continuum.Residual.Arms.Swap
