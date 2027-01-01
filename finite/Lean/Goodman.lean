module

public import PairIntegral

@[expose] public section

/-! # Goodman's lower bound for a measurable simple edge event -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S]

structure Graph (S : Type*) [MeasurableSpace S] where
  edge : S → S → ℝ
  meas : Measurable (uncurry edge)
  symm : ∀ x y, edge x y = edge y x
  binary : ∀ x y, edge x y = 0 ∨ edge x y = 1

namespace Graph
variable (E : Graph S) {ν : Measure S}

def degree (ν : Measure S) (x : S) := ∫ y, E.edge x y ∂ν
def density (ν : Measure S) := ∫ z, E.edge (z 0) (z 1) ∂iid ν 2
def tri (z : Tuple S 3) := E.edge (z 0) (z 1) * E.edge (z 0) (z 2) * E.edge (z 1) (z 2)
def wedge (z : Tuple S 3) := E.edge (z 0) (z 1) * E.edge (z 0) (z 2)
def paired (z : Tuple S 2) := E.edge (z 0) (z 1)

lemma b (x y) : 0 ≤ E.edge x y ∧ E.edge x y ≤ 1 := by
  rcases E.binary x y with h|h <;> simp [h]

lemma u (x y) : ‖E.edge x y‖ ≤ 1 := by
  rcases E.binary x y with h|h <;> simp [h]

lemma proj {X : Type*} [MeasurableSpace X] {x y : X → S} (mx : Measurable x)
    (my : Measurable y) : Measurable (fun t => E.edge (x t) (y t)) :=
  E.meas.comp (mx.prodMk my)

lemma at_index {n} (i j : Fin n) : Measurable (fun z : Tuple S n => E.edge (z i) (z j)) :=
  E.proj (measurable_pi_apply _) (measurable_pi_apply _)

lemma degree_meas (ν : Measure S) [IsProbabilityMeasure ν] :
    Measurable (E.degree ν) :=
  E.meas.stronglyMeasurable.integral_prod_right'.measurable

variable [IsProbabilityMeasure ν]

lemma edge_it {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x y : X → S} (mx : Measurable x) (my : Measurable y) :
    Integrable (fun t => E.edge (x t) (y t)) μ :=
  EquivariantThinning.Boxes.int_bdd (E.proj mx my) fun _ => E.u _ _

lemma pair_it : Integrable E.paired (iid ν 2) :=
  EquivariantThinning.Boxes.int_bdd (E.at_index _ _) fun _ => E.u _ _

lemma wedge_it : Integrable E.wedge (iid ν 3) :=
  integral_bdd_mul (E.at_index _ _) (fun _ => E.u _ _) (E.at_index _ _) (fun _ => E.u _ _)

lemma tri_it : Integrable E.tri (iid ν 3) :=
  integral_bdd_mul ((E.at_index _ _).mul (E.at_index _ _))
    (fun _ => norm_product (E.u _ _) (E.u _ _)) (E.at_index _ _) (fun _ => E.u _ _)

lemma degree_u (ν : Measure S) [IsProbabilityMeasure ν] (x : S) : ‖E.degree ν x‖ ≤ 1 := by
  calc
    _ ≤ ∫ y, ‖E.edge x y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : S, (1 : ℝ) ∂ν := integral_mono
      (E.edge_it measurable_const measurable_id).norm (integrable_const _) (fun _ => E.u _ _)
    _ = 1 := by simp

lemma average (ν : Measure S) [IsProbabilityMeasure ν] :
    E.density ν = ∫ x, E.degree ν x ∂ν := two E.pair_it

lemma wedge_integral :
    (∫ z, E.wedge z ∂iid ν 3) = ∫ x, E.degree ν x * E.degree ν x ∂ν := by
  rw [three E.wedge_it]
  have l (z : Tuple S 2) : (∫ w, E.wedge ![z 0,z 1,w] ∂ν) =
      E.edge (z 0) (z 1) * E.degree ν (z 0) :=
    integral_const_mul (μ := ν) (E.edge (z 0) (z 1)) (E.edge (z 0))
  have it : Integrable (fun z => E.edge (z 0) (z 1) * E.degree ν (z 0)) (iid ν 2) :=
    integral_bdd_mul (E.at_index _ _) (fun _ => E.u _ _)
      ((E.degree_meas ν).comp (measurable_pi_apply 0)) (fun _ => E.degree_u _ _)
  simp_rw [l]
  rw [two it]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,integral_mul_const]
  rfl

lemma square_le : E.density ν ^ 2 ≤ ∫ z, E.wedge z ∂iid ν 3 := by
  let r := E.density ν
  have it := EquivariantThinning.Boxes.int_bdd (μ := ν) (E.degree_meas ν) (E.degree_u ν)
  have jt : Integrable (fun x => (2*r)*E.degree ν x - r^2) ν :=
    (it.const_mul _).sub (integrable_const _)
  have st : Integrable (fun x => E.degree ν x * E.degree ν x) ν :=
    integral_bdd_mul (E.degree_meas ν) (E.degree_u ν) (E.degree_meas ν) (E.degree_u ν)
  have a := integral_mono jt st (fun x => by
    change 2*r*E.degree ν x - r^2 ≤ E.degree ν x * E.degree ν x
    nlinarith [sq_nonneg (E.degree ν x - r)])
  rw [integral_sub (it.const_mul _) (integrable_const _),integral_const_mul,← E.average,
    integral_const,probReal_univ,one_smul] at a
  rw [E.wedge_integral]
  unfold r at a
  linarith

theorem goodman :
    E.density ν * (2*E.density ν - 1) ≤ ∫ z, E.tri z ∂iid ν 3 := by
  let π : Perm 3 := Equiv.swap 0 1
  let v (z : Tuple S 3) := E.wedge (perm π z)
  let f (z : Tuple S 3) := E.edge (z 0) (z 1)
  have iv : Integrable v (iid ν 3) := (mp_perm ν π).integrable_comp_of_integrable E.wedge_it
  have iw : Integrable (fun z => E.wedge z + v z) (iid ν 3) := E.wedge_it.add iv
  have it : Integrable f (iid ν 3) :=
    EquivariantThinning.Boxes.int_bdd (E.at_index _ _) fun _ => E.u _ _
  have l : ∀ z, E.wedge z + v z - f z ≤ E.tri z := by
    intro z
    change E.edge (z 0) (z 1) * E.edge (z 0) (z 2) +
      E.edge (z 1) (z 0) * E.edge (z 1) (z 2) - E.edge (z 0) (z 1) ≤ _
    rw [E.symm (z 1) (z 0),tri]
    rcases E.binary (z 0) (z 1) with e|e <;>
      rcases E.binary (z 0) (z 2) with g|g <;> rcases E.binary (z 1) (z 2) with h|h <;>
      norm_num [e,g,h]
  have u := integral_mono (show Integrable (fun z => E.wedge z + v z - f z)
    (iid ν 3) from iw.sub it) E.tri_it l
  have e : (∫ z, v z ∂iid ν 3) = ∫ z, E.wedge z ∂iid ν 3 :=
    pull (mp_perm ν π) ((E.at_index _ _).mul (E.at_index _ _))
  have h : (∫ z, f z ∂iid ν 3) = E.density ν := xy_pair E.meas
  rw [integral_sub iw it,integral_add E.wedge_it iv,e,h] at u
  linarith [E.square_le (ν := ν)]

end Graph

end Pairs
end FinitePoissonSplitting
