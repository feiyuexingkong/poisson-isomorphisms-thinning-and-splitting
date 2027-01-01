module

public import CodingUpper

@[expose] public section

/-!
# The optimal exponent for a fixed base coset

Take both infima, first over all Borel predictors and then over all
equivariant marked splittings. Constants in the two-sided estimates
are independent of the translate and level. In particular the order
is exact as the observing volume tends to infinity.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

open Marked
namespace Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (U : Tower G) (η : Measure G)
    {a b : ℝ} {μ : Measure (Config G)}

abbrev Marking (G : Type*) [TopologicalSpace G] := Config G → Config (G × ℝ)

def optimum (a b : ℝ) (μ : Measure (Config G)) (cost : Marking G → Marking G → ℝ) :=
  sInf {v | ∃ A B, Competitor η a b μ A B ∧ v = cost A B}

lemma bounds {cost : Marking G → Marking G → ℝ} {A B : Marking G} {r t : ℝ}
    (p : Competitor η a b μ A B) (u : cost A B ≤ t)
    (l : ∀ P Q, Competitor η a b μ P Q → r ≤ cost P Q) :
    r ≤ optimum η a b μ cost ∧ optimum η a b μ cost ≤ t := by
  let V := {v | ∃ P Q, Competitor η a b μ P Q ∧ v = cost P Q}
  have m : cost A B ∈ V := ⟨A,B,p,rfl⟩
  have g : ∀ v ∈ V, r ≤ v := by
    rintro _ ⟨P,Q,h,rfl⟩
    exact l P Q h
  exact ⟨le_csInf ⟨_,m⟩ g,(csInf_le ⟨r,fun v hv => g v hv⟩ m).trans u⟩

def optimalSingle (a b : ℝ) (μ : Measure (Config G)) (x : G) (k : ℕ) :=
  optimum η a b μ fun A _ => U.singleRisk x k μ A

def optimalJoint (a b : ℝ) (μ : Measure (Config G)) (x : G) (k : ℕ) :=
  optimum η a b μ (U.jointRisk x k μ)

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
    [η.IsHaarMeasure]

theorem codetail (hnd : ¬ DiscreteTopology G) (hb : 0 < b) (hle : b ≤ a)
    (hv : 9*a/b^2 ≤ η.real U.base.H)
    (grow : Tendsto (fun k => η.real (U.chain k).H) atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, Config.Poisson η (a+b) μ → ∀ x k,
      let v := η.real (U.box x k)
      (c * Real.exp (-b*v) ≤ U.optimalSingle η a b μ x k ∧
        U.optimalSingle η a b μ x k ≤ Real.exp (-b*v)) ∧
      (c * Real.exp (-min a b*v) ≤ U.optimalJoint η a b μ x k ∧
        U.optimalJoint η a b μ x k ≤ 2 * Real.exp (-min a b*v)) := by
  have ha := hb.trans_le hle
  have lt : b * η.real U.base.H < (a+b) * η.real U.base.H :=
    mul_lt_mul_of_pos_right (lt_add_of_pos_left _ ha) (U.base.volume_pos η)
  let r := Occupancy.tilt lt
  obtain ⟨F,H,A,B,h⟩ := U.sharp η hnd hb hle hv grow
  refine ⟨r.d / r.t,div_pos r.pd r.pt,?_⟩
  intro μ hm x k
  have := hm.probability
  obtain ⟨u,_,v⟩ := U.upper x k (h.exact μ hm x k)
  have p := competitor h hm
  constructor
  · exact bounds η (cost := fun A _ => U.singleRisk x k μ A) p u
      (fun _ _ q => U.single_lower x k hnd ha hb hm q r)
  apply bounds η (cost := U.jointRisk x k μ) p v
  intro P Q q
  rw [min_eq_right hle]
  exact (U.single_lower x k hnd ha hb hm q r).trans (U.first_le_joint x k)

theorem positive_risk (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hb : 0 < b)
    (hm : Config.Poisson η (a+b) μ) {A B : Marking G} (q : Competitor η a b μ A B)
    (x : G) (k : ℕ) :
    0 < U.singleRisk x k μ A ∧ 0 < U.singleRisk x k μ B := by
  let r := Occupancy.tilt (mul_lt_mul_of_pos_right (lt_add_of_pos_left b ha) (U.base.volume_pos η))
  let s := Occupancy.tilt (mul_lt_mul_of_pos_right (lt_add_of_pos_left a hb) (U.base.volume_pos η))
  refine ⟨(mul_pos (div_pos r.pd r.pt) (Real.exp_pos _)).trans_le
    (U.single_lower x k hnd ha hb hm q r),?_⟩
  rw [add_comm] at hm
  exact (mul_pos (div_pos s.pd s.pt) (Real.exp_pos _)).trans_le
    (U.single_lower x k hnd hb ha hm q.swap s)

end Tower
end PoissonGroups
