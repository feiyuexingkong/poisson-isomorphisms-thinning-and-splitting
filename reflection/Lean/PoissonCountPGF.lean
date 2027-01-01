module

public import PoissonCounts

@[expose] public section

/-! # Joint probability generating functions of counts in disjoint bounded Borel sets -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


open Palm Palm.Config Forward
variable {ι : Type*} [Fintype ι] {A : ι → Set ℝ} {z : ι → ℝ}

open Classical in
def testCounts (A : ι → Set ℝ) (z : ι → ℝ) (t : ℝ) :=
  ∏ i, if t ∈ A i then z i else 1

lemma test_meas (m : ∀ i, MeasurableSet (A i)) (z : ι → ℝ) :
    Measurable (testCounts A z) := by
  classical
  exact Finset.measurable_prod _ fun i _ =>
    Measurable.ite (m i) measurable_const measurable_const

lemma test_bounds (A : ι → Set ℝ) (h : ∀ i, z i ∈ Icc 0 1) (t : ℝ) :
    testCounts A z t ∈ Icc 0 1 := by
  classical
  have p (i) : (if t ∈ A i then z i else 1) ∈ Icc (0:ℝ) 1 := by
    split
    · exact h _
    exact ⟨zero_le_one,le_rfl⟩
  exact ⟨Finset.prod_nonneg fun i _ => (p i).1,
    Finset.prod_le_one₀ (fun i _ => (p i).1) (fun i _ => (p i).2)⟩

lemma test_weight (A : ι → Set ℝ) (z : ι → ℝ) (c : Packet.Cloud ℝ) :
    weight (testCounts A z) c = ∏ i, z i ^ Packet.count (A i) c := by
  classical
  unfold weight testCounts
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  have e := Finset.prod_filter (s := c.pts) (fun t => t ∈ A i) (fun _ => z i)
  rw [← e,Finset.prod_const]
  rfl

lemma test_complement (d : Pairwise (fun i j => Disjoint (A i) (A j))) (z : ι → ℝ) (t : ℝ) :
    1 - testCounts A z t = ∑ i, (A i).indicator (fun _ => 1 - z i) t := by
  classical
  by_cases h : ∃ i, t ∈ A i
  · obtain ⟨i,hi⟩ := h
    have e (j : ι) (v : j ≠ i) : t ∉ A j := fun hj => (Set.disjoint_left.mp (d v)) hj hi
    rw [testCounts,Finset.prod_eq_single i,Finset.sum_eq_single i]
    · simp [hi]
    · exact fun j _ v => indicator_of_notMem (e j v) _
    · simp
    · exact fun j _ v => ite_eq_right (e j v)
    · simp
  push Not at h
  simp [testCounts,h]

lemma test_integral {T : ℝ} (m : ∀ i, MeasurableSet (A i))
    (d : Pairwise (fun i j => Disjoint (A i) (A j))) (b : ∀ i, A i ⊆ Icc 0 T)
    (z : ι → ℝ) :
    (∫ t in Icc 0 T, 1 - testCounts A z t) = ∑ i, volume.real (A i) * (1-z i) := by
  let f := fun i => (A i).indicator (fun _ => 1-z i)
  have k : ∀ i ∈ Finset.univ, Integrable (f i) (volume.restrict (Icc 0 T)) :=
    fun i _ => (integrable_const _).indicator (m i)
  have e : (fun t => 1 - testCounts A z t) = fun t => ∑ i, f i t :=
    funext (test_complement d z)
  rw [e,integral_finsetSum _ k]
  apply Finset.sum_congr rfl
  intro i _
  rw [show f i = (A i).indicator (fun _ => 1-z i) from rfl,integral_indicator (m i),
    Measure.restrict_restrict (m i),inter_eq_left.mpr (b i),setIntegral_const,smul_eq_mul]

/-- The generating functional determines the joint count generating
function on every finite disjoint family. Both zero and one are allowed
as arguments, including the cases of void probabilities and empty sets. -/
theorem joint_pgf {a : ℝ} {P : Measure Config} (p : HomogeneousPoisson a P)
    (m : ∀ i, MeasurableSet (A i)) (b : ∀ i, Bornology.IsBounded (A i))
    (d : Pairwise (fun i j => Disjoint (A i) (A j))) (hz : ∀ i, z i ∈ Icc 0 1) :
    (∫ X, ∏ i, z i ^ countIn (A i) X ∂P) =
      ∏ i, Real.exp (a * volume.real (A i) * (z i - 1)) := by
  obtain ⟨s,T,hT,u⟩ := enclose b
  let B := fun i => back s (A i)
  have mb : ∀ i, MeasurableSet (B i) := fun i => back_meas (m i) s
  have db : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun _ _ h => (d h).preimage _
  have e (X : Config) :
      weight (testCounts B z) (window 0 T (move s X)) = ∏ i, z i ^ countIn (A i) X := by
    rw [test_weight]
    exact Finset.prod_congr rfl fun i _ => congrArg (z i ^ ·) (window_count (u i) X)
  simp_rw [← e]
  rw [p.2 s T hT _ (test_meas mb z) (test_bounds B hz),
    test_integral mb db (fun i => back_subset (u i)),Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [show volume.real (B i) = _ from back_size s (A i)]
  congr 1
  ring

theorem exponential_counts {a : ℝ} (ha : 0 < a) (m : ∀ i, MeasurableSet (A i))
    (b : ∀ i, Bornology.IsBounded (A i))
    (d : Pairwise (fun i j => Disjoint (A i) (A j))) (hz : ∀ i, z i ∈ Icc 0 1) :
    (∫ X, ∏ i, z i ^ countIn (A i) X ∂stationaryRenewal (exponential a)) =
      ∏ i, Real.exp (a * volume.real (A i) * (z i - 1)) :=
  joint_pgf (homogeneous ha) m b d hz

end RenewalSymmetry.Poisson
