module

public import StarCertificate

@[expose] public section

/-!
# Exact reduction from equal partition of positive integers
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace IntegerStar
open scoped StarData

variable {K : Type*} [Fintype K] (D : IntegerStar K)

variable [Nonempty K] (u : K → ℕ) (h : ∀ i, 0 < u i)

include h in
lemma sum_pos : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

/-- The implicit denominator is 9 times the sum of the input integers. -/
def reduction : IntegerStar K where
  a := 4 * ∑ i, u i
  b i := 2 * u i
  c := 3 * ∑ i, u i
  ha := Nat.mul_pos (by decide) (sum_pos u h)
  hb i := Nat.mul_pos (by decide) (h i)
  hc := Nat.mul_pos (by decide) (sum_pos u h)

lemma den_reduction : (reduction u h).den = 9 * ∑ i, u i := by
  simp only [den,reduction,← Finset.mul_sum]
  omega

lemma fixed_masses :
    (reduction u h).data.a = 4/9 ∧ (reduction u h).data.B = 2/9 ∧
      (reduction u h).data.c = 1/3 := by
  have z : (0:ℝ) < ↑(∑ i, u i) := by exact_mod_cast sum_pos u h
  simp only [StarData.B,data,den_reduction,← Finset.sum_div,← Nat.cast_sum]
  change (↑(4 * ∑ i, u i) : ℝ) / ↑(9 * ∑ i, u i) = 4/9 ∧
    (↑(∑ i, 2*u i) : ℝ) / ↑(9 * ∑ i, u i) = 2/9 ∧
    (↑(3 * ∑ i, u i) : ℝ) / ↑(9 * ∑ i, u i) = 1/3
  rw [← Finset.mul_sum]
  simp only [Nat.cast_mul]
  norm_num
  have p : (0:ℝ) < ∑ i, (u i : ℝ) := by simpa using z
  constructor
  · field_simp
  constructor <;> field_simp
  ring

def Partitionable (u : K → ℕ) := ∃ U : Finset K, ∑ i ∈ U, u i = ∑ i ∈ Uᶜ, u i

lemma split_reduction (U : Finset K) :
    ((∑ i ∈ U, (reduction u h).data.b i) ≤ (reduction u h).data.L ∧
      (∑ i ∈ Uᶜ, (reduction u h).data.b i) ≤ (reduction u h).data.L) ↔
    ∑ i ∈ U, u i = ∑ i ∈ Uᶜ, u i := by
  rw [side_iff,side_iff,checkSide,checkSide,den_reduction]
  have e := Finset.sum_add_sum_compl U u
  simp only [reduction,← Finset.mul_sum]
  omega

theorem partition_reduction :
    Universal (reduction u h).data.model.law (reduction u h).data.model.G ↔ Partitionable u := by
  rw [StarData.universal_iff _ (fixed_masses u h).2.2.ge,StarData.Splits,Partitionable]
  exact exists_congr fun U => split_reduction u h U

end IntegerStar
end Tori
end EquivariantThinning
