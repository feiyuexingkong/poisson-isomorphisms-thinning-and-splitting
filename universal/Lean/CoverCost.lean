module

public import MixedHole

@[expose] public section

/-! # Multiscale covering by iterated finite nets -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def gapAt (o : Space d) (R a q : ℝ) : Set (State d) :=
  {w | ∃ z, dist z o ≤ R ∧ ∀ i, w.2 i < q → 2*a ≤ dist z (pt w i)}

theorem goodAt {a q : ℝ} (h : w ∉ gapAt 0 R a q) : Covers w q R (2*a) := by
  intro z hz
  by_contra b
  exact h ⟨z,hz,fun i hi => le_of_not_gt fun l => b ⟨i,hi,l⟩⟩

/-- Translate and rescale one fixed finite net. -/
theorem cover_step {ρ : Measure (State d)} [IsFiniteMeasure ρ] {D : Set (State d)}
    {t : Finset (Space d)} (ht : Mesh t) {a q M : ℝ} (l : 0 < R)
    (local_bound : ∀ y, ρ.real (D ∩ gapAt y (R/100) a q) ≤ M) (o : Space d) :
    ρ.real (D ∩ gapAt o R a q) ≤ (t.card:ℝ)*M := by
  let f (u : Space d) := D ∩ gapAt (o + R • u) (R/100) a q
  have sub : D ∩ gapAt o R a q ⊆ ⋃ u ∈ t, f u := by
    rintro w ⟨m,z,hz,b⟩
    obtain ⟨u,hu,h⟩ := ht R l (z-o) (by rwa [dist_zero_right,← dist_eq_norm])
    refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,m,z,?_,b⟩⟩
    rw [dist_eq_norm,← sub_sub]
    rw [dist_eq_norm] at h
    exact h.le
  refine (measureReal_mono sub (measure_ne_top ρ _)).trans ((measureReal_biUnion_finset_le t f).trans ?_)
  simpa using Finset.sum_le_sum (s := t) (fun u _ => local_bound (o + R • u))

theorem cover_cost {ρ : Measure (State d)} [IsFiniteMeasure ρ] {D : Set (State d)}
    {t : Finset (Space d)} (ht : Mesh t) {a q M : ℝ} (ha : 0 < a)
    (local_bound : ∀ y, ρ.real (D ∩ hole y a q) ≤ M) (k : ℕ) (o : Space d) :
    ρ.real (D ∩ gapAt o (100*a*2^k) a q) ≤ (t.card:ℝ)^(k+1)*M := by
  induction k generalizing o with
  | zero =>
    rw [pow_zero,mul_one,pow_one]
    refine cover_step (ρ := ρ) (D := D) (q := q) (a := a) ht (by positivity) (fun y => ?_) o
    refine le_trans (measureReal_mono ?_ (measure_ne_top ρ _)) (local_bound y)
    rintro w ⟨m,z,hz,b⟩
    refine ⟨m,fun i e => le_of_not_gt fun hi => ?_⟩
    change dist (pt w i) y < a at e
    linarith [b i hi,dist_triangle z y (pt w i),dist_comm y (pt w i)]
  | succ k ih =>
    rw [pow_succ (t.card:ℝ),mul_comm _ (t.card:ℝ),mul_assoc (t.card:ℝ)]
    refine cover_step (ρ := ρ) (D := D) (q := q) (a := a) ht (by positivity) (fun y => ?_) o
    refine le_trans (measureReal_mono ?_ (measure_ne_top ρ _)) (ih y)
    rintro w ⟨m,z,hz,b⟩
    rw [pow_succ] at hz
    exact ⟨m,z,by linarith [dist_nonneg (x := z) (y := y)],b⟩

end UniversalPoisson.Levels
