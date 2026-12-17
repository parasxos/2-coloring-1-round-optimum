module

public import StrictKernelIntegrals
public import TreeNovel

@[expose] public section


/-! A03. An arbitrary triple of measurable decision tables for a
single new type satisfies the joint, first-order optimality inequality. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Colouring.Tree Colouring.Tree.Novel
open Collapse (Bounded bbits)
open Hessian

abbrev Pair := I × I
abbrev Table := Pair → ℝ
structure Bit (L : Table) : Prop where
  bd : Bounded L
  bit : ∀ p, L p = 0 ∨ L p = 1

variable {f : Rule} {L C R : Table}
def hit (A : Table) (B : T → ℝ) := ∫ p : T, A (p.1,p.2.1)*B p
def score (f : Rule) (L C R : Table) :=
  ((∫ p, L p)+(∫ p, C p)+(∫ p, R p))-
    (hit L (bits f)+hit C (fun p => L p.2)+hit R (fun p => C p.2)+
      (∫ p : T, bits f p * R p.2))

def mark (f : Rule) (L C R : Table) : Event := {p |
  if p.1=0 then L p.2=1 else if p.2.1=0 then C (p.1,p.2.2)=1
  else if p.2.2=0 then R (p.1,p.2.1)=1 else f p=true}

lemma marked (hf : Measurable f) (hl : Bit L) (hc : Bit C) (hr : Bit R) :
    MeasurableSet (mark f L C R) := by
  have aux {a : T → I} {P Q : T → Prop} (ha : Measurable a)
      (hp : MeasurableSet {x | P x}) (hq : MeasurableSet {x | Q x}) :
      MeasurableSet {x | if a x=0 then P x else Q x} := by
    have h := measurableSet_eq_fun ha (measurable_const (a:=(0:I)))
    convert (h.inter hp).union (h.compl.inter hq) using 1
    ext x; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff]
    split <;> tauto
  exact aux measurable_fst (measurableSet_eq_fun (hl.bd.meas.comp measurable_snd) measurable_const)
    (aux measurable_snd.fst (measurableSet_eq_fun
      (hc.bd.meas.comp (measurable_fst.prodMk measurable_snd.snd)) measurable_const)
      (aux measurable_snd.snd (measurableSet_eq_fun
        (hr.bd.meas.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const)
        (event_meas hf)))

lemma score_top (hf : Measurable f) (h : Best 1 (event f))
    (hl : Bit L) (hc : Bit C) (hr : Bit R) :
    score f L C R ≤ 3*M (event f)-4*J (event f) := by
  set G := mark f L C R
  have hg := marked hf hl hc hr
  have hj : MeasurableSet (joint G) :=
    (hg.preimage (show Measurable (fun x : Novel.Four I => (x.1,x.2.1,x.2.2.1)) by fun_prop)).inter
      (hg.preimage measurable_snd)
  let v : Measure I := volume
  let d := Measure.dirac (0:I)
  have he : MeasurePreserving (fun _ : I => (0:I)) v d :=
    ⟨measurable_const, by simp [d,Measure.map_const]⟩
  have ne : ∀ᵐ p : T, p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))).and
      (measurePreserving_snd.quasiMeasurePreserving.ae
        ((measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))).and
        (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I)))))
  have hm : Novel.mean G v v v = M (event f) := by
    apply measureReal_congr (μ:=volume (α:=T))
    filter_upwards [ne] with p hp
    simp [G,mark,event,hp.1,hp.2.1,hp.2.2]
  have he' : adjacent G v v v v = J (event f) := by
    apply measureReal_congr (μ:=volume (α:=Tree.Quad))
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I)),
      measurePreserving_snd.quasiMeasurePreserving.ae ne] with p hp hn
    simp [G,mark,event,both,joint,Tree.left,hp,hn.1,hn.2.1,hn.2.2]
  have upper := new_type h hg v 0 hm he'
  have idv := MeasurePreserving.id v
  have idp := idv.prod idv
  have insert {X : Type} [MeasurableSpace X] {i : T → X} {ν : Measure X}
      (hi : MeasurePreserving i volume ν) {S : Set X} (hs : MeasurableSet S)
      (B : T → ℝ) (hb : ∀ᵐ p, (S.indicator (1:X → ℝ)) (i p) = B p) :
      ν.real S = ∫ p, B p := by
    erw [← integral_indicator_one hs,← hi.map_eq,integral_map hi.aemeasurable
      ((show Measurable (1:X → ℝ) from measurable_const).indicator hs).aestronglyMeasurable]
    exact integral_congr_ae hb
  have fst (B : Table) : (∫ p : T, B p.2) = ∫ p, B p := by
    rw [Measure.volume_eq_prod,integral_fun_snd,probReal_univ,one_smul]
  have m1 : Novel.mean G d v v = ∫ p, L p := by
    rw [← fst]
    apply insert (he.prod idp) hg
    filter_upwards with p
    rcases hl.bit p.2 with e|e <;> simp [indicator,Prod.map,mark,e]
  have m2 : Novel.mean G v d v = ∫ p, C p := by
    have mp : MeasurePreserving (fun p : T => (p.1,p.2.2)) volume volume :=
      (MeasurePreserving.id v).prod measurePreserving_snd
    rw [← mp.map_eq,integral_map mp.aemeasurable hc.bd.meas.aestronglyMeasurable]
    apply insert (idv.prod (he.prod idv)) hg
    filter_upwards [ne] with p hp
    rcases hc.bit (p.1,p.2.2) with e|e <;> simp [indicator,Prod.map,mark,e,hp.1]
  have m3 : Novel.mean G v v d = ∫ p, R p := by
    have mp : MeasurePreserving (fun p : T => (p.1,p.2.1)) volume volume :=
      (MeasurePreserving.id v).prod measurePreserving_fst
    rw [← mp.map_eq,integral_map mp.aemeasurable hr.bd.meas.aestronglyMeasurable]
    apply insert (idv.prod (idv.prod he)) hg
    filter_upwards [ne] with p hp
    rcases hr.bit (p.1,p.2.1) with e|e <;> simp [indicator,Prod.map,mark,e,hp.1,hp.2.1]
  have ad {a b c u : Measure I} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      [IsProbabilityMeasure c] [IsProbabilityMeasure u] (i : T → Novel.Four I)
      (hi : MeasurePreserving i volume (a.prod (b.prod (c.prod u))))
      (B : T → ℝ) (hb : ∀ᵐ p, (joint G).indicator (1:Novel.Four I → ℝ) (i p) = B p) :
      adjacent G a b c u = ∫ p, B p := insert hi hj B hb
  have j1 : adjacent G d v v v = hit L (bits f) := by
    apply ad (fun p => (0,p)) (by
      constructor
      · fun_prop
      rw [← Measure.dirac_prod]
      rfl)
    filter_upwards [ne] with p hp
    rcases hl.bit (p.1,p.2.1) with e|e <;>
      simp [indicator,G,mark,bits,event,joint,e,hp.1,hp.2.1,hp.2.2] <;> congr 1
  have prepend {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] :
      MeasurePreserving (fun x => ((0:I),x)) μ (d.prod μ) :=
    ⟨by fun_prop, by rw [← Measure.dirac_prod]⟩
  have j2 : adjacent G v d v v = hit C (fun p => L p.2) := by
    apply ad _ (idv.prod prepend)
    filter_upwards [ne] with p hp
    rcases hc.bit (p.1,p.2.1) with e|e <;> rcases hl.bit p.2 with z|z <;>
      simp [indicator,G,mark,joint,e,z,hp.1,Prod.map]
  have j3 : adjacent G v v d v = hit R (fun p => C p.2) := by
    apply ad _ (idv.prod (idv.prod prepend))
    filter_upwards [ne] with p hp
    rcases hr.bit (p.1,p.2.1) with e|e <;> rcases hc.bit p.2 with z|z <;>
      simp [indicator,G,mark,joint,e,z,hp.1,hp.2.1,Prod.map]
  have j4 : adjacent G v v v d = ∫ p : T, bits f p * R p.2 := by
    have append : MeasurePreserving (fun x => (x,(0:I))) v (v.prod d) :=
      ⟨by fun_prop, by rw [← Measure.prod_dirac]⟩
    apply ad _ (idv.prod (idv.prod append))
    filter_upwards [ne] with p hp
    rcases hr.bit p.2 with e|e <;>
      simp [indicator,G,mark,bits,event,joint,e,hp.1,hp.2.1,hp.2.2,Prod.map] <;> congr 1
  dsimp only at upper
  unfold score
  rw [← m1,← m2,← m3,← j1,← j2,← j3,← j4]
  simpa only [one_mul,mul_one] using upper

#print axioms score_top
end Colouring.Continuum.Stripe
