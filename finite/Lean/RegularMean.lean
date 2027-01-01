module

public import RegularGraph

@[expose] public section

/-! # Uniformity of each singleton in the two-size construction -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {E : Graph S} {r a b : ℝ} {g : S → ℝ}

lemma avg_vertex {n} (i : Fin n) (mg : Measurable g) :
    (∫ z, g (z i) ∂iid ν n) = ∫ x, g x ∂ν :=
  pull (measurePreserving_eval (fun _ => ν) i) mg

lemma Regular.density (h : Regular ν E r) : E.density ν = r := by
  rw [E.average]
  unfold Regular at h
  simp only [h,integral_const,probReal_univ,one_smul]

lemma Regular.first (h : Regular ν E r) (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, E.paired z * g (z 0) ∂iid ν 2) = r * ∫ x, g x ∂ν := by
  have it : Integrable (fun z => E.paired z * g (z 0)) (iid ν 2) :=
    E.pair_it.mul_bdd (mg.comp (measurable_pi_apply _)).aestronglyMeasurable
      (ae_of_all _ fun _ => bg _)
  rw [two it,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (integral_mul_const (μ := ν) (g x) (E.edge x)).trans (congrArg (· * g x) (h x)))

lemma Regular.second (h : Regular ν E r) (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, E.paired z * g (z 1) ∂iid ν 2) = r * ∫ x, g x ∂ν := by
  refine Eq.trans ?_ (h.first mg bg)
  have m : Measurable (fun z : Tuple S 2 => E.paired z * g (z 0)) :=
    (E.at_index _ _).mul (mg.comp (measurable_pi_apply _))
  rw [← pull (mp_perm ν (Equiv.swap 0 1)) m]
  exact integral_congr_ae (ae_of_all _ fun z =>
    congrArg (· * g (z 1)) (E.symm (z 0) (z 1)))

namespace Choice
variable (D : Choice ν E r a b)

omit [IsProbabilityMeasure ν] in
lemma weighted_meas (i : Fin 3) (mg : Measurable g) :
    Measurable (fun z : Tuple S 3 => wt D.W z * g (z i)) :=
  D.meas.mul (mg.comp (measurable_pi_apply _))

lemma weighted_it (i : Fin 3) (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    Integrable (fun z : Tuple S 3 => wt D.W z * g (z i)) (iid ν 3) :=
  (Integrable.of_bound D.meas.aestronglyMeasurable 3 (ae_of_all _ D.bound)).mul_bdd
    (mg.comp (measurable_pi_apply _)).aestronglyMeasurable (ae_of_all _ fun _ => bg _)

lemma first (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, wt D.W z * g (z 0) ∂iid ν 3) = ∫ x, g x ∂ν := by
  have h := D.pair_average (g := fun z => g (z 0)) (mg.comp (measurable_pi_apply _))
    (fun _ => bg _)
  rw [D.regular.first mg bg,avg_vertex _ mg] at h
  refine h.trans ?_
  rw [← mul_assoc,← add_mul,D.mass,one_mul]

lemma second (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, wt D.W z * g (z 1) ∂iid ν 3) = ∫ x, g x ∂ν := by
  have h := D.pair_average (g := fun z => g (z 1)) (mg.comp (measurable_pi_apply _))
    (fun _ => bg _)
  rw [D.regular.second mg bg,avg_vertex _ mg] at h
  refine h.trans ?_
  rw [← mul_assoc,← add_mul,D.mass,one_mul]

lemma singleton (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    (∫ z, wt D.W z * g (z 2) ∂iid ν 3) = ∫ x, g x ∂ν := by
  let v (z : Tuple S 3) := wt D.W z * g (z 2)
  let u (z : Tuple S 3) := wt D.W (perm rotate z) * g (z 2)
  let t (z : Tuple S 3) := wt D.W (perm (rotate*rotate) z) * g (z 2)
  have iu : Integrable u (iid ν 3) :=
    (mp_perm ν rotate).integrable_comp_of_integrable (D.weighted_it 1 mg bg)
  have it : Integrable t (iid ν 3) :=
    (mp_perm ν (rotate*rotate)).integrable_comp_of_integrable (D.weighted_it 0 mg bg)
  have mu : (∫ z, u z ∂iid ν 3) = ∫ x, g x ∂ν :=
    (pull (mp_perm ν rotate) (D.weighted_meas 1 mg)).trans (D.second mg bg)
  have mt : (∫ z, t z ∂iid ν 3) = ∫ x, g x ∂ν :=
    (pull (mp_perm ν (rotate*rotate)) (D.weighted_meas 0 mg)).trans (D.first mg bg)
  have plus : Integrable (fun z => v z + u z) (iid ν 3) := (D.weighted_it 2 mg bg).add iu
  have e (z) : v z + u z + t z = 3 * g (z 2) := by
    unfold v u t
    rw [← add_mul,← add_mul]
    exact congrArg (· * g (z 2)) (D.cyclic z)
  have q : (∫ z, v z + u z + t z ∂iid ν 3) = 3 * ∫ x, g x ∂ν := by
    simp_rw [e,integral_const_mul,avg_vertex _ mg]
  rw [integral_add plus it,integral_add (D.weighted_it 2 mg bg) iu,mu,mt] at q
  linarith

end Choice

end Pairs
end FinitePoissonSplitting
