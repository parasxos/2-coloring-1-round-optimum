module

public import SharpMatchTrial

@[expose] public section


/-! K07. Pass to the one-sided trace with all three mass faces. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
open scoped Topology
open ShellLimit


lemma limit_face {v : ℕ → I} (hg : Measurable g) (ha : Alternating g) (r:I)
    (c : Approach v (σ l)) :
    Tendsto (fun n => facePrice g r (v n)) atTop (𝓝 (billTrace g r l)) := by
  let R := Ioo (small g) (σ l)
  have bf : Conv (R ×ˢ R) (fun n => fst₃ g (v n)) (incomingTrace g l) := by
    refine ⟨fun n => fst_bd hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [prior_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [fst₃,Large.U,hn,sub_sub_cancel]
  have bc : Conv (R ×ˢ R) (fun n => mid₃ g (v n)) (centralTrace g l) := by
    refine ⟨fun n => mid_bd' hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [middle_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [mid₃,Large.U,hn,sub_sub_cancel]
  have be : Conv (R ×ˢ R) (fun n => end₃ g (v n)) (outgoingTrace g l) := by
    refine ⟨fun n => end_bd hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [incident_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [end₃,Large.U,hn,sub_sub_cancel]
  have hi := row_bd (incoming_bd hg l) (small g) (σ l)
  have hc := row_bd (central_bd hg l) (small g) (σ l)
  have he := col_bd (outgoing_bd hg l) (small g) (σ l)
  have eq : billTrace g r l = trace g l+(r:ℝ)*(
      ((∫ y in R, rr g l y) + ∫ y in R,ri g l y) + ∫ y in R,ck g l y) := by
    unfold billTrace bill
    rw [Large.total_eq hg,
      integral_add (total_bd hg l).int.integrableOn
        ((((hc.add hi).add he).int.const_mul _).integrableOn),
      integral_const_mul,integral_add (hc.add hi).int.integrableOn he.int.integrableOn,
      integral_add hc.int.integrableOn hi.int.integrableOn]
  rw [eq]
  refine (limit_actual hg ha c).add (Tendsto.const_mul _ ?_)
  simp_rw [split_M hg,plane_col (end_bd hg _)]
  simpa only [add_assoc,add_comm,add_left_comm,plane,rr,ri,ck] using
    (c.moving (c.row_lim bf)).add ((c.moving (c.row_lim bc)).add (c.moving (c.col_lim be)))

#print axioms limit_face
end Colouring.Continuum.Residual.Arms.Step
