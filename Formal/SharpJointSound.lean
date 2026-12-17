module

public import SharpJointData
public import SharpJointBox

@[expose] public section


/-! W16. Every true box comparison holds on the entire real box.
The fit of W and B only uses upper and lower bounds supplied by Data. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (split_holds)
variable {k d z H i j f c h B W : ℝ} {K D Z : Box}

private lemma rat (n m:ℕ) (x:ℝ) (h:x=(n:ℝ)/m) :
    ((OfNat.ofNat n:Box)/OfNat.ofNat m).Holds x := by
  rw [h]; exact (Box.ofNat_holds n).div (Box.ofNat_holds m)

private lemma center_holds (hk:K.Holds k) : (center K).Holds (P k) := by
  have n:=Box.ofNat_holds
  have o:=Box.one_holds
  exact (o.div (n 8)).sub ((hk.sub (o.div (n 2))).sq.div (n 2))

private lemma poly_holds (hk:K.Holds k) (hd:D.Holds d) : (polyBox K D).Holds (poly k d) := by
  have x:=hk.sub (rat 4 10 0.4 (by norm_num))
  exact (((rat 95712 1000000 0.095712 (by norm_num)).sub
    ((rat 14088 100000 0.14088 (by norm_num)).mul x)).add
    (x.sq.mul (((rat 6192 10000 0.6192 (by norm_num)).sub
      ((rat 918 1000 0.918 (by norm_num)).mul x)).sub
      ((rat 73 100 0.73 (by norm_num)).mul x.sq)))).add
    (hd.mul (((((rat 41 100 0.41 (by norm_num)).mul x.sq).add
      ((rat 118 1000 0.118 (by norm_num)).mul x)).sub
      (rat 5184 10000 0.5184 (by norm_num))).add ((rat 15 100 0.15 (by norm_num)).mul hd)))

namespace Data
variable (a:Data k d z H i j f c h B W)
include a

lemma height_holds (hk:K.Holds k) (hz:Z.Holds z) : (heightBox K Z).Holds H := by
  have l:=(rat 104 1000 0.104 (by norm_num)).add ((rat 15 100 0.15 (by norm_num)).mul hz)
  have s:=(Box.one_holds.sub hk).div (Box.ofNat_holds 2)
  exact l.span ((rat 1266 10000 0.1266 (by norm_num)).bot ((center_holds hk).add
    (((rat 72 1000 0.072 (by norm_num)).mul hz.sq).div (l.add s)))) a.hl (le_min a.hu a.hs)

lemma budget_holds (hd:D.Holds d) (hz:Z.Holds z) {F:Box} (hf:F.Holds f) :
    (budgetBox D Z F).Holds W := by
  have u:=(rat 624 100000 0.00624 (by norm_num)).sub ((rat 27 1000 0.027 (by norm_num)).mul hd)
  have v:=(((rat 4842 100000 0.04842 (by norm_num)).mul hf).sub
    (rat 742 100000 0.00742 (by norm_num))).add ((rat 635 100000 0.00635 (by norm_num)).mul hz)
  exact Box.zero_holds.span (u.bot v) a.wp (le_min a.wd a.wf)

set_option maxHeartbeats 1600000 in
theorem test_sound (hk:K.Holds k) (hd:D.Holds d) (hz:Z.Holds z) (ht:test K D Z) :
    cost k d H f i j c h z B W < gain k d H f j c h z := by
  have n:=Box.ofNat_holds
  have o:=Box.one_holds
  have zero:=Box.zero_holds
  have two : (2:Box).Holds 2 := n 2
  have four : (4:Box).Holds 4 := n 4
  have six : (6:Box).Holds 6 := n 6
  have hf:(firstBox K D Z).Holds f := by
    have hu:=((o.sub hk).sub (hd.add hz)).div two
    rw [←a.fe] at hu
    exact hu.raise (rat 144 1000 0.144 (by norm_num)) a.fl
  have hi:(leftBox K D Z).Holds i := by
    have hu:=((o.sub hk).sub (hd.sub hz)).div two
    rw [←a.ie] at hu
    exact hu.raise (rat 155 1000 0.155 (by norm_num)) a.il
  have hj:(rightBox K D Z).Holds j := by
    have hu:=((o.sub hk).add (hd.sub hz)).div two
    rw [←a.je] at hu
    exact hu.raise (rat 225 1000 0.225 (by norm_num)) a.jl
  have hH:=a.height_holds hk hz
  have hw:=a.budget_holds hd hz hf
  have hc:=hH.add (hz.div two)
  have hh:=hH.sub (hz.div two)
  rw [←a.ce] at hc
  rw [←a.he] at hh
  have hc:=hc.cap (rat 161 1000 0.161 (by norm_num)) a.cmax
  have hh:=hh.cap (rat 125 1000 0.125 (by norm_num)) a.hmax
  have hb:=zero.span ((rat 11 1000 0.011 (by norm_num)).bot (hw.div hj)) a.bp (le_min a.bu a.bw)
  have hX:=(o.sub hk).add hh
  have hY:=hi.add ((rat 4 10 0.4 (by norm_num)).mul hc)
  have hs:=(o.sub hk).div two
  have hT:=((((rat 378 100 3.78 (by norm_num)).sub ((rat 242 100 2.42 (by norm_num)).mul hk)).add
    ((rat 82 100 0.82 (by norm_num)).mul hd)).add
    ((rat 292 100 2.92 (by norm_num)).mul (hH.add (center_holds hk)))).div (hH.add hs)
  have hW:=(((hk.sub (two.mul hH)).mul (hd.sub hz).sq).div four).sub
    ((rat 72 1000 0.072 (by norm_num)).mul hz.sq)
  have hδ:=((((o.div two).sub (hH.div two)).add (hz.div four)).sub hj).top zero
  have hv:=(((rat 24 10 2.4 (by norm_num)).add ((two.mul hY).div hk)).add
    (((o.add (hY.div hk)).mul ((hc.add (rat 7 100 0.07 (by norm_num))).add
      ((hb.add (hz.mul hc)).div hf))).div hj)).sub ((rat 864 100 8.64 (by norm_num)).mul hc)
  have hv':=(two.add (hY.div hk)).add (hX.div hf)
  have hm:=(rat 325 100000 0.00325 (by norm_num)).div hk
  have ea:=(hv.sub (hT.mul (hi.sub hm))).top zero
  have eb:=(hv'.sub (hT.mul (hj.sub hm))).top zero
  have lhs:=((rat 13 1000 0.013 (by norm_num)).mul (ea.top eb)).bot
    (hw.mul ((ea.div (hi.sub hm)).top (eb.div (hj.sub hm))))
  have hw' : ((1/100:Box)).Holds 0.01 := by
    convert o.div (n 100) using 1
    norm_num
  have hl:=((((((rat 784 1000 0.784 (by norm_num)).add
    ((rat 94 100 0.94 (by norm_num)).mul hH)).sub
    ((rat 69 100 0.69 (by norm_num)).mul hk)).sub
    (hw'.mul hd)).sub ((rat 19 10 1.9 (by norm_num)).mul hz)).sub ((hX.mul hc).div hf)).add
    ((rat 144 100 1.44 (by norm_num)).mul (rat 22 100 0.22 (by norm_num)))
  have rhs:=(((poly_holds hk hd).add (hz.mul hl)).add (hT.mul hW)).add
    ((rat 144 100 1.44 (by norm_num)).mul
      ((rat 29 100000 0.00029 (by norm_num)).add ((six.mul hc).mul hδ.sq)))
  unfold test at ht
  simp only [Bool.or_eq_true] at ht
  rcases ht with ((((he|he)|he)|he)|he)|ok
  · exact (hf.not_empty he).elim
  · exact (hi.not_empty he).elim
  · exact (hj.not_empty he).elim
  · exact (hH.not_empty he).elim
  · exact (hw.not_empty he).elim
  exact lhs.below rhs ok

theorem sound (hk:K.Holds k) (hd:D.Holds d) (hz:Z.Holds z) (ht:Covered K D Z) :
    cost k d H f i j c h z B W < gain k d H f j c h z := by
  obtain ⟨s,hs⟩:=ht
  induction s generalizing K D Z with
  | leaf => exact a.test_sound hk hd hz hs
  | x _ _ ih ih' =>
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp hs
    exact (split_holds hk).elim (fun h => ih h hd hz hl) (fun h => ih' h hd hz hr)
  | y _ _ ih ih' =>
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp hs
    exact (split_holds hd).elim (fun h => ih hk h hz hl) (fun h => ih' hk h hz hr)
  | w _ _ ih ih' =>
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp hs
    exact (split_holds hz).elim (fun h => ih hk hd h hl) (fun h => ih' hk hd h hr)

#print axioms sound
end Data
end Colouring.Continuum.Residual.Localize.Joint
