module

public import CheckingLevels

@[expose] public section

/-! # A low central height and a finite empty test -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem coordinate_hole {s q : ℝ} (hs : s ≤ 1) (h : s ≤ q)
    (i : ℕ) (D : Finset ℕ) :
    seeds ℕ ({u | u i < s} ∩ Set.pi (D : Set ℕ) (fun _ => Ici q)) ≤
      ENNReal.ofReal s * seeds ℕ (Set.pi (D : Set ℕ) (fun _ => Ici q)) := by
  by_cases e : i ∈ D
  · have a : {u : ℕ → ℝ | u i < s} ∩ Set.pi (D : Set ℕ) (fun _ => Ici q) = ∅ := by
      exact eq_empty_of_forall_notMem fun _ m => (not_lt_of_ge (h.trans (m.2 i e))) m.1
    rw [a,measure_empty]
    exact bot_le
  let A (j : ℕ) := if i = j then Iio s else Ici q
  have m (j : ℕ) : MeasurableSet (A j) := by
    unfold A
    split
    · exact measurableSet_Iio
    exact measurableSet_Ici
  have b : {u : ℕ → ℝ | u i < s} ∩ Set.pi (D : Set ℕ) (fun _ => Ici q) =
      Set.pi (↑(insert i D : Finset ℕ)) A := by
    ext u
    constructor
    · rintro ⟨l,p⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl|a
      · simpa [A] using l
      rw [show A j = Ici q from ite_eq_right (by rintro rfl; contradiction)]
      exact p j a
    intro p
    constructor
    · simpa [A] using p i (Finset.mem_insert_self _ _)
    intro j hj
    simpa only [A,ite_eq_right (show i ≠ j by rintro rfl; exact e hj)] using
      p j (Finset.mem_insert_of_mem hj)
  have u : unitLaw (Iio s) = ENNReal.ofReal s := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := unitLaw)),unit_cdf hs]
  rw [b,seeds,Measure.infinitePi_pi _ (fun j _ => m j),Finset.prod_insert e,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici),show A i = Iio s from ite_eq_left rfl,u]
  apply le_of_eq
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [show A j = Ici q from ite_eq_right (by rintro rfl; contradiction)]

end UniversalPoisson.Levels
