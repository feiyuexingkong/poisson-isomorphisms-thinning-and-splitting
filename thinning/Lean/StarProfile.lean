module

public import StarThreshold
public import StarError

@[expose] public section

/-!
# Minimizing the fixed-mass error and a two-leaf example
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

def discrepancy (U : Finset K) := |(∑ i ∈ U, D.b i) - 1/9|

def closest := (Finset.exists_min_image Finset.univ D.discrepancy Finset.univ_nonempty).choose

def epsilon := D.discrepancy D.closest

lemma minimizer (U : Finset K) : D.epsilon ≤ D.discrepancy U :=
  (Finset.exists_min_image Finset.univ D.discrepancy Finset.univ_nonempty).choose_spec.2 U
    (Finset.mem_univ _)

lemma price (a : D.a = 4/9) (b : D.B = 2/9) (U : Finset K) :
    D.graph.priceAt (∑ i ∈ U, D.b i) = D.discrepancy U * (1/9 + D.discrepancy U) := by
  exact D.graph.fixed_price (D.a_eq.trans a) (D.b_eq.trans b)
    (Finset.sum_nonneg fun i _ => (D.hb i).le)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun i _ _ => (D.hb i).le) : (∑ i ∈ U, D.b i) ≤ D.B).trans_eq D.b_eq.symm)

theorem profile (a : D.a = 4/9) (b : D.B = 2/9) :
    pairBest D.model.law D.model.G 1 = D.epsilon * (1/9 + D.epsilon) := by
  obtain ⟨⟨U,h⟩,p⟩ := D.star_error
  refine le_antisymm (p ⟨D.closest,D.price a b _⟩) ?_
  rw [← h,D.price a b]
  have l : 0 ≤ D.epsilon := abs_nonneg _
  have q := D.minimizer U
  exact mul_le_mul q (by linarith only [q]) (by linarith only [l]) (l.trans q)

def two (e : ℝ) (l : 0 < e) (h : e < 1/9) : StarData (Fin 2) where
  a := 4/9
  b i := if i = 0 then 1/9 + e else 1/9 - e
  c := 1/3
  ha := by norm_num
  hb i := by split <;> linarith
  hc := by norm_num
  sum := by simp [Fin.sum_univ_two]; ring

lemma two_discrepancy (e : ℝ) (l : 0 < e) (h : e < 1/9) :
    (two e l h).epsilon = e := by
  let M := two e l h
  have d : M.discrepancy {0} = e := by
    simp [M,discrepancy,two,abs_of_pos l]
  refine le_antisymm ((M.minimizer _).trans_eq d) ?_
  have g (U : Finset (Fin 2)) : e ≤ M.discrepancy U := by
    have z : ∑ i ∈ U, M.b i = ∑ i, if i ∈ U then M.b i else 0 := by
      rw [Finset.sum_ite_mem,Finset.univ_inter]
    rw [discrepancy,z,Fin.sum_univ_two,abs_eq_max_neg,le_max_iff]
    by_cases a : (0 : Fin 2) ∈ U <;> by_cases b : (1 : Fin 2) ∈ U <;>
      simp only [a,b,M,two,ite_true,ite_false] <;> norm_num <;> first | left; linarith | right; linarith
  exact g M.closest

end StarData
end Tori
end EquivariantThinning
