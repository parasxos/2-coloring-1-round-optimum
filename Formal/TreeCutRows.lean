module

public import TreeCut

@[expose] public section


/-! Six exact rational rows. The strict inequalities needed below are
checked over the reals by normalization of rational expressions. -/

noncomputable section
namespace Colouring.Sharp.CutBudget

def V : ℝ := 0.37269
def U := 1-2*V
def slope (v t : ℝ) := 2*(v^2+v*t+t^2)-v-t

structure Row where
  l : ℝ
  r : ℝ
  strong : Bool

namespace Row

def k (a : Row) := 1-2*a.l
def g (a : Row) := slope V a.r
def E (a : Row) := a.g / a.r^2
def Z (a : Row) := a.E / (1-a.E)
def D (a : Row) := a.E*(V-a.l)
def J (a : Row) := a.g / (0.87*a.l)
def m (a : Row) := min 0.0067 (a.J*(V-a.l))
def L (a : Row) := max (0.87*a.l) (a.l-a.D*(1+V/U))
def R (a : Row) := a.g / a.L
def n (a : Row) := a.m + max a.k (V+a.D)*a.D
def c (a : Row) := 2*cutCurvature a.k 0.2554
def b (a : Row) := if a.strong then (0:ℝ) else max (1-3*a.l) 0
def baseZZ (a : Row) := V^2/2+a.k^2/128
def baseZT (a : Row) := a.k+V*(1+V/U)+a.n*(1+a.D/U)/U
def zz (a : Row) := a.baseZZ +
  if a.strong then (1.25*a.D+11*a.n)^2/3-0.095*U else a.b*a.k+a.D^2
def ze (a : Row) := V^2+a.b*(V+a.D)
def zt (a : Row) := a.baseZT + if a.strong then 0.095*a.D/a.l else 0
def et (a : Row) := a.k+V/U
def wt (a : Row) := 1+(a.D+V)/U
def B (a : Row) := 1+(a.m+a.k*a.D)/U^2
def zW (a : Row) := 2*a.B+V/U^2
def zE (a : Row) := V*a.B+V/U
def diag (a : Row) := a.c-a.zz*a.Z^2
def mix (a : Row) := max (a.zt*a.Z*a.R/2-a.c) 0

structure Valid (a : Row) : Prop where
  low : 0.29 ≤ a.l
  top : a.r ≤ V
  need : a.strong = true → 0.365 ≤ a.l
  gp : 0 < a.g
  high : a.E < 1
  cost : 0 < a.c
  zeroW : a.zW*a.J^2/4 < a.c
  zeroE : a.zE*a.E*a.J/4 < a.c
  ze : a.ze*a.Z*a.E/2 ≤ a.c
  zw : a.b*a.Z*a.J/2 ≤ a.c
  et : a.et*a.E*a.R/2 ≤ a.c
  wt : a.wt*a.J*a.R/2 ≤ a.c
  diagonal : 0 < a.diag
  determinant : a.mix^2 < a.c*a.diag

local macro "check_row" : tactic => `(tactic|
  constructor <;> norm_num [D, k, g, E, Z, J, m, L, R, n, c, b, baseZZ, baseZT,
    zz, ze, zt, et, wt, B, zW, zE, diag, mix, cutCurvature, slope, U, V, min_def, max_def])

set_option maxHeartbeats 1000000

theorem row₁ : Valid ⟨0.29,0.34,false⟩ := by check_row
theorem row₂ : Valid ⟨0.34,0.36,false⟩ := by check_row
theorem row₃ : Valid ⟨0.36,0.365,false⟩ := by check_row
theorem row₄ : Valid ⟨0.365,0.37,true⟩ := by check_row
theorem row₅ : Valid ⟨0.37,0.3715,true⟩ := by check_row
theorem row₆ : Valid ⟨0.3715,0.37269,true⟩ := by check_row

theorem select {t : ℝ} (hl : 0.29 < t) (ht : t < V) :
    ∃ a : Row, a.Valid ∧ a.l ≤ t ∧ t ≤ a.r := by
  rcases le_total t 0.34 with h|h
  · exact ⟨_,row₁,hl.le,h⟩
  rcases le_total t 0.36 with i|i
  · exact ⟨_,row₂,h,i⟩
  rcases le_total t 0.365 with j|j
  · exact ⟨_,row₃,i,j⟩
  rcases le_total t 0.37 with p|p
  · exact ⟨_,row₄,j,p⟩
  rcases le_total t 0.3715 with q|q
  · exact ⟨_,row₅,p,q⟩
  exact ⟨_,row₆,q,ht.le⟩

#print axioms select

end Row
end Colouring.Sharp.CutBudget
