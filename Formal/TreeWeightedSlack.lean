module

public import Mathlib

@[expose] public section


/-! W06. Parent scalar cancellation. All moments are in length units.
The three derivative inputs refer to transported parent decisions.
No extremum of the residual by itself is used. -/

noncomputable section
namespace Colouring.Weighted

structure Parent where
  h : ℝ
  z : ℝ
  L : ℝ
  e : ℝ
  β : ℝ
  U : ℝ
  W : ℝ
  m : ℝ

namespace Parent
variable (d : Parent)

def t := d.L+d.h
def q := d.t+d.z
def N := 1+d.t+d.q
def s := 1+d.t
def a := 1+d.h
def c := d.h+d.z
def k := 1-d.z
def v := d.a-d.β
def A := d.β*d.v-d.U
def S := d.e*(d.z-d.e)
def P := d.L*d.e*(d.z/2-d.e/3)
def Q := (8-d.N*(d.N-3)^2-12*d.N*(d.e-d.z/2)^2)/96

def euler := 4*d.Q-1/6+d.h^2/2+d.h^3/3+
  d.z*(d.N/4+3*d.h^2/2+d.h-1/4)+d.z^2*(d.N/4+2*d.h+1/2)+11*d.z^3/12-
  4*d.P-d.k*d.L*d.e/2-(d.h+(1+d.z)/2)*d.S

def adjustedMean := d.t*(d.N^2-d.t*d.q)+d.z*d.N*d.s+d.z^2*d.L+
  2*d.s^3/3+d.a^3/3+d.z/2*(d.s^2-d.a^2)-d.P-(d.N^3-d.t*d.q+d.S)/2

def exchangeLength := 2*d.k*d.a^2-2*d.m+d.z*d.U+d.c*(d.W+d.U)+d.z*d.c*d.β
  - d.a^2+d.z*d.a+d.z^2*(d.β-d.a-d.h)-d.z^3

def exchangeGap := d.L*d.e/2-d.m+d.a^2/2+d.c*d.U+d.z*d.U+
  2*d.z*(d.c*d.β-d.h*d.a-(d.N+1)/8)+d.z^2*d.β-3*d.z^2*(d.h+5/12)-3*d.z^3/2

def transfer (D₀ : ℝ) :=
  -d.S+D₀-d.a^2+d.z*d.a+d.z*(d.U+d.c*d.v)+d.z^2*(d.β+d.c-d.a-d.h)-d.z^3

def slack := d.c*(d.U-d.W)-d.z*(d.A-1/4-2*d.c^2+(d.β-1/2-2*d.c)^2)-d.L*(d.z-d.e)

theorem exchange : d.exchangeLength-2*d.exchangeGap = -d.slack := by
  unfold exchangeLength exchangeGap slack A v k a c N q t
  ring

theorem derivative (D₀ : ℝ) :
    d.transfer D₀ = D₀-(d.k*d.a^2+d.S-d.z*(d.U-d.h*d.β)) := by
  unfold transfer v a c k
  ring

theorem adjust :
    d.adjustedMean-d.k*d.a^2/2+d.S/2+d.L*(d.z-d.e)/2+3*d.z*d.c*(1+d.c)/2 =
      d.euler := by
  unfold adjustedMean euler s k a c P S Q N q t
  ring

theorem correction {D₀ D₁ T : ℝ}
    (ht : D₁=2*d.k*d.a^2-2*d.m+d.c*(d.U+d.W)+T)
    (hc : D₁+d.z*d.c*d.β=D₀+d.z*d.c*d.v+d.z^2*d.c)
    (hd : d.transfer D₀=0)
    (hm : d.m-d.z*d.U-d.z^2*d.β=d.adjustedMean)
    (he : d.c*(d.U+2*d.z*d.β)=d.euler) :
    T=d.slack := by
  rw [d.derivative] at hd
  rw [←d.adjust,←hm] at he
  unfold slack A v a c at *
  linarith only [ht,hc,hd,he]

theorem sign {D₀ D₁ T : ℝ}
    (ht : D₁=2*d.k*d.a^2-2*d.m+d.c*(d.U+d.W)+T)
    (hc : D₁+d.z*d.c*d.β=D₀+d.z*d.c*d.v+d.z^2*d.c)
    (hd : d.transfer D₀=0)
    (hm : d.m-d.z*d.U-d.z^2*d.β=d.adjustedMean)
    (he : d.c*(d.U+2*d.z*d.β)=d.euler)
    (hx : d.exchangeLength-2*d.exchangeGap≤0) :
    0≤T := by
  rw [d.exchange] at hx
  rw [d.correction ht hc hd hm he]
  exact neg_nonpos.mp hx

#print axioms sign
end Parent
end Colouring.Weighted
