module

public import DeletionRule

@[expose] public section

/-!
# A finite linear transportation test on triples and pairs
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

/-- Entries record the mass of triples with deleted label x and ordered
survivor labels yz. Cyclic summation gives the supply equation for each
unordered triple, with the common multiplicity cancelled. -/
structure TripleTable (M : I → I → I → ℝ) : Prop where
  sym : ∀ x y z, M x y z = M x z y
  pos : ∀ x y z, 0 ≤ M x y z
  supply : ∀ x y z, M x y z + M y z x + M z x y = 3 * F.w x * F.w y * F.w z
  allowed : ∀ x y z, F.edge x y → F.edge x z → M x y z = 0
  demand : ∀ y z, ∑ x, M x y z = F.w y * F.w z

theorem triple_table_iff : F.TripleRule ↔ ∃ M, F.TripleTable M := by
  rw [triple_iff]
  constructor
  · rintro ⟨k,a⟩
    let M (x y z) := F.w x * F.w y * F.w z * k x y z
    refine ⟨M,?_,?_,?_,?_,?_⟩
    · intro x y z
      unfold M
      rw [a.sym]
      ring
    · intro x y z
      exact mul_nonneg (mul_nonneg (mul_nonneg (F.pos _).le (F.pos _).le) (F.pos _).le)
        (a.pos _ _ _)
    · intro x y z
      unfold M
      rw [← a.sum x y z]
      ring
    · intro x y z e h
      simp [M,a.allowed _ _ _ e h]
    · intro y z
      have l (x) : M x y z = F.w y * F.w z * (F.w x * k x y z) := by unfold M; ring
      simp only [l,← Finset.mul_sum,a.output,mul_one]
  · rintro ⟨M,a⟩
    let k (x y z) := M x y z / (F.w x * F.w y * F.w z)
    have h (i : I) := (F.pos i).ne'
    refine ⟨k,?_,?_,?_,?_,?_⟩
    · intro x y z
      unfold k
      rw [a.sym]
      ring
    · intro x y z
      exact div_nonneg (a.pos _ _ _)
        (mul_nonneg (mul_nonneg (F.pos _).le (F.pos _).le) (F.pos _).le)
    · intro x y z
      unfold k
      field_simp [h]
      linarith only [a.supply x y z]
    · intro x y z e p
      simp [k,a.allowed _ _ _ e p]
    · intro y z
      have l (x) : F.w x * k x y z = M x y z / (F.w y * F.w z) := by
        unfold k
        field_simp [h]
      simp only [l,← Finset.sum_div,a.demand,div_self (mul_ne_zero (h y) (h z))]

end Family
end Tori
end EquivariantThinning
