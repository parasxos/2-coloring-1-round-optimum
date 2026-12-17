module

public import StrictMatchOffer
public import StrictResetOrdered

@[expose] public section


/-! K07. Ordered trial with the weighted cost on both altered sections. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData
lemma cost_of {q t T':I} {ε : ℝ} (hε : 0≤ε) (hg : Measurable g) (hw : w ≤ m)
    (hi : ∀ᵐ x:I, (m<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → q<x))
    (hn : ∀ᵐ x:I, q<x → x<w → 1-(q:ℝ)-ε ≤ N g x i)
    (ho : ∀ᵐ z:I, g (i,j,z) = true → t<z)
    (hd : ∀ᵐ z:I, T'<z → D g j z ≤ 1-(t:ℝ)) (ht : (T':ℝ) = (t:ℝ))
    (hp : offer g r i j (Ioi m) (filled g T' i j) ≤ bid g r i j) :
    (1+(r:ℝ)-q-t-ε)*(N g i j-(1-(m:ℝ))) ≤
      max (N g i j-((t:ℝ)-r)) 0*(1-(t:ℝ)-D g i j) + ((m:ℝ)-w) := by
  let v := volume.real (filled g T' i j)
  have he : D g i j ≤ v := measureReal_mono (μ:=volume)
    (show outSet g i j ⊆ filled g T' i j from subset_union_left)
  have hv : v ≤ 1-(t:ℝ) := by
    have hr : t≤T' := show (t:ℝ)≤T' from by linarith only [ht]
    rw [← length t]
    apply len_ae
    filter_upwards [ho] with z hz h
    exact Or.elim h hz (fun h => hr.trans_lt h)
  have hv' : 1-(T':ℝ) ≤ v := by
    rw [← length]
    exact measureReal_mono (show Ioi T' ⊆ filled g T' i j from subset_union_right)
  have hi' : 1-(m:ℝ) ≤ N g i j := by
    rw [← length]
    exact len_ae (show Ioi m ≤ᵐ[volume] inc g i j from hi.mono fun _ hx => hx.1)
  have e := mul_le_mul (le_max_left (N g i j-((t:ℝ)-r)) 0) (sub_le_sub_right hv (D g i j))
    (sub_nonneg.mpr he) (le_max_right _ _)
  have hn' := mul_le_mul_of_nonneg_right
    (show 1-(t:ℝ) ≤ v by linarith only [hv',ht]) (sub_nonneg.mpr hi')
  have h₁ := fill_income hε hg hw hi hn
  have h₂ := fill_expense hg hd i
  rw [bid,offer,offer,pay,pay,length] at hp
  change 1-(m:ℝ)+v-(1-(m:ℝ))*v- (∫ x in Ioi m, N g x i) - (∫ z in filled g T' i j, D g j z)-(r:ℝ)*(1-(m:ℝ)+v)
    ≤ N g i j + D g i j - N g i j * D g i j - (∫ x in inc g i j, N g x i) -
      (∫ z in outSet g i j, D g j z)-(r:ℝ)*(N g i j+D g i j) at hp
  unfold v at *
  linarith only [h₁,h₂,hp,e,hn']


#print axioms cost_of

end Colouring.Continuum.Residual.Arms.Step
