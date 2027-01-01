module

public import StarThreshold

@[expose] public section

/-!
# Integer-weight encoding of rational star instances
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

/-- Positive integer weights with implicit common denominator equal
to the total. Every positive rational probability vector has this form. -/
structure IntegerStar (K : Type*) where
  a : ℕ
  b : K → ℕ
  c : ℕ
  ha : 0 < a
  hb : ∀ i, 0 < b i
  hc : 0 < c

namespace IntegerStar

variable {K : Type*} [Fintype K] (D : IntegerStar K)

def den := D.a + (∑ i, D.b i) + D.c

lemma den_pos : 0 < D.den := by
  have h := D.hc
  unfold den
  omega

lemma den_real : (0:ℝ) < D.den := by exact_mod_cast D.den_pos

def data : StarData K where
  a := D.a / (D.den : ℝ)
  b i := D.b i / (D.den : ℝ)
  c := D.c / (D.den : ℝ)
  ha := div_pos (by exact_mod_cast D.ha) D.den_real
  hb i := div_pos (by exact_mod_cast D.hb i) D.den_real
  hc := div_pos (by exact_mod_cast D.hc) D.den_real
  sum := by
    rw [← Finset.sum_div,← add_div,← add_div]
    have h : (D.a : ℝ) + (∑ i, (D.b i : ℝ)) + D.c = D.den := by
      simp [den]
    rw [h,div_self D.den_real.ne']

def checkSide (x : ℕ) := 2*x + D.a ≤ D.den ∧ x + 2*D.a ≤ D.den

lemma small_iff {x : ℕ} : (x:ℝ) / D.den ≤ D.data.L ↔ D.checkSide x := by
  have h := D.den_real
  rw [StarData.L,le_min_iff,checkSide]
  change (_ ≤ (1 - (D.a:ℝ) / D.den) / 2 ∧ _ ≤ 1 - 2*((D.a:ℝ) / D.den)) ↔ _
  constructor
  · rintro ⟨a,b⟩
    field_simp at a b
    constructor
    · have p : 2 * (x:ℝ) + D.a ≤ D.den := by linarith only [a]
      exact_mod_cast p
    · have p : (x:ℝ) + 2*D.a ≤ D.den := by linarith only [b]
      exact_mod_cast p
  · rintro ⟨a,b⟩
    have p : 2 * (x:ℝ) + D.a ≤ D.den := by exact_mod_cast a
    have q : (x:ℝ) + 2*D.a ≤ D.den := by exact_mod_cast b
    constructor <;> field_simp <;> linarith only [p,q]

lemma large_iff : 1/3 ≤ D.data.c ↔ D.den ≤ 3*D.c := by
  change 1/3 ≤ (D.c:ℝ) / D.den ↔ _
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 3) D.den_real,one_mul,mul_comm]
  exact_mod_cast Iff.rfl

lemma side_iff (U : Finset K) :
    (∑ i ∈ U, D.data.b i) ≤ D.data.L ↔ D.checkSide (∑ i ∈ U, D.b i) := by
  rw [← D.small_iff,Nat.cast_sum,Finset.sum_div]
  rfl

end IntegerStar
end Tori
end EquivariantThinning
