module

public import IndependentPartition

@[expose] public section

/-!
# Left-invariant ordering of bounded triples on an arbitrary group
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open PoissonGroups (Perm Tuple gcode gcode_stable gcode_meas groupCode)
namespace Triples
variable [Group E] [IsTopologicalGroup E] [IsIsometricSMul E E] [ProperSpace E]
  [BorelSpace E]


def best (x : Tuple E 3) := ∀ π : Perm 3, π ≠ 1 → gcode x < gcode (perm π x)

def charts (Q : Config E) (x : Tuple E 3) :=
  Injective x ∧ ofCloud (sample x) = Q ∧
    (∀ i j, dist (x i) (x j) ≤ 2) ∧ best x

omit [IsIsometricSMul E E] in
lemma test : MeasurableSet {p : Config E × Tuple E 3 | charts p.1 p.2} := by
  have mb : MeasurableSet {x : Tuple E 3 | best x} := by
    unfold best
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun π => MeasurableSet.iInter fun _ =>
      measurableSet_lt gcode_meas (gcode_meas.comp (Measurable.of_eval
        (fun i => measurable_pi_apply (π i))))
  have md : MeasurableSet {x : Tuple E 3 | ∀ i j, dist (x i) (x j) ≤ 2} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const
  exact (measurable_injective.preimage measurable_snd).inter
    ((measurableSet_eq_fun (measurable_ofCloud.comp (measurable_sample.comp measurable_snd))
      measurable_fst).inter ((md.inter mb).preimage measurable_snd))

omit [IsIsometricSMul E E] [IsTopologicalGroup E] in
lemma unique (Q : Config E) (x y : Tuple E 3) (hx : charts Q x) (hy : charts Q y) :
    x = y := by
  have e : sample x = sample y := by
    apply IIDCloud.Cloud.ext
    exact Finset.coe_injective (congrArg Config.pts (hx.2.1.trans hy.2.1.symm))
  obtain ⟨π,rfl⟩ := perm_of_sample_eq hx.1 hy.1 e
  by_cases h : π = 1
  · subst π
    rfl
  have h1 := hx.2.2.2 π h
  have h2 := hy.2.2.2 π⁻¹ (inv_ne_one.mpr h)
  have eq : perm π⁻¹ (perm π x) = x := by
    funext i
    simp [perm]
  rw [eq] at h2
  exact (lt_asymm h1 h2).elim

def family : Set (Config E) := {Q | ∃ x, charts Q x}

omit [IsIsometricSMul E E] [IsTopologicalGroup E] in
lemma member {Q : Config E} {x : Tuple E 3} (h : charts Q x) {z : E} :
    z ∈ Q.pts ↔ ∃ i, x i = z := by
  rw [← h.2.1]
  exact mem_sample h.1

omit [IsIsometricSMul E E] [IsTopologicalGroup E] in
lemma reorders {x : Tuple E 3} (hx : Injective x)
    (hi : Injective (fun π : Perm 3 => gcode (perm π x)))
    (h : ∀ i, x i ∈ closedBall (1:E) 1) : ofCloud (sample x) ∈ family := by
  obtain ⟨π,_,hp⟩ := Finset.exists_min_image Finset.univ
    (fun π : Perm 3 => gcode (perm π x)) Finset.univ_nonempty
  refine ⟨perm π x,hx.comp π.injective,congrArg ofCloud (sample_perm π x),?_,?_⟩
  · intro i j
    have a := mem_closedBall.mp (h (π i))
    have b := mem_closedBall.mp (h (π j))
    change dist (x (π i)) (x (π j)) ≤ 2
    linarith [dist_triangle_right (x (π i)) (x (π j)) (1:E)]
  intro σ hs
  have u : π ≠ π * σ := fun e => hs (mul_left_cancel (show π*σ = π*1 by rw [← e,mul_one]))
  exact lt_of_le_of_ne (hp (π * σ) (Finset.mem_univ _)) (fun e => u (hi e))

lemma left (g : E) {Q : Config E} {x : Tuple E 3} (h : charts Q x) :
    charts (carry (IsometryEquiv.mulLeft g) Q) (fun i => g*x i) := by
  have a : Injective (fun i => g * x i) := fun _ _ e => h.1 (mul_left_cancel e)
  refine ⟨a,?_,fun i j => by rw [dist_mul_left]; exact h.2.2.1 _ _,?_⟩
  · apply Config.ext
    ext z
    change z ∈ (sample _).pts ↔ ∃ y ∈ Q.pts, g*y = z
    rw [mem_sample a]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨x i,(member h).mpr ⟨i,rfl⟩,rfl⟩
    rintro ⟨y,hq,rfl⟩
    obtain ⟨i,rfl⟩ := (member h).mp hq
    exact ⟨i,rfl⟩
  intro π hp
  have eq (y : Tuple E 3) : gcode (fun i => g * y i) = gcode y :=
    gcode_stable _ ⟨g,rfl⟩ y
  exact (eq x).trans_lt ((h.2.2.2 π hp).trans_eq (eq (perm π x)).symm)

end Triples
end Homogeneous
