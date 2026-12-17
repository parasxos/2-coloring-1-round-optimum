module

public import StrictEulerData
public import StrictKernelFinal

@[expose] public section


/-! W03. The two centered complements of the ordinary degrees. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}


def nB (h:Rule) (b:I→ℝ) (v:Pair) := ∫ x,b x*(1-W h x v.1 v.2)
def dB (h:Rule) (b:I→ℝ) (v:Pair) := ∫ y,b y*(1-W h v.1 v.2 y)

lemma nB_bd (hh:Measurable h) (hb:Bounded b) : Bounded (nB h b) :=
  ((hb.comp measurable_snd).mul ((Bounded.const _).sub
    ((bbits hh).comp measurable_swap))).row

lemma dB_bd (hh:Measurable h) (hb:Bounded b) : Bounded (dB h b) :=
  ((hb.comp measurable_snd).mul ((Bounded.const _).sub
    ((bbits hh).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))))).row

#print axioms nB_bd
#print axioms dB_bd
end Colouring.Continuum.Residual.Arms
