module

public import StarGraph

@[expose] public section

/-!
# Collecting the leaves into a single type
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

namespace Star

variable {F} (T : F.Star)

def label3 (i : I) : Fin 3 := if i = T.hub then 0 else if F.edge T.hub i then 1 else 2

def w (j : Fin 3) := if j = 0 then T.a else if j = 1 then T.b else T.c

lemma total : ∑ j, T.w j = 1 := by
  norm_num [Fin.sum_univ_succ,w,c]

lemma pos (b : 0 < T.b) (c : 0 < T.c) (j) : 0 < T.w j := by
  unfold w
  split_ifs
  · exact T.a_pos
  · exact b
  · exact c

lemma sums (f : Fin 3 → ℝ) : ∑ i, F.w i * f (T.label3 i) = ∑ j, T.w j * f j := by
  have term (i) : F.w i * f (T.label3 i) =
      F.w i * f 2 + (if i = T.hub then F.w i else 0) * (f 0 - f 2) +
        (if i ∈ T.leaves then F.w i else 0) * (f 1 - f 2) := by
    by_cases h : i = T.hub
    · subst i
      simp [label3,F.irrefl]
      ring
    · by_cases e : F.edge T.hub i <;> simp [label3,h,e]
      ring
  simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,F.total,F.membership,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  norm_num [Fin.sum_univ_succ,w,c,b,a]
  ring

lemma edge3 (x y : I) (b : 0 < T.b) (c : 0 < T.c) :
    (TwoCircles.model T.w (T.pos b c) T.total).edge (T.label3 x) (T.label3 y) ↔ F.edge x y := by
  rw [TwoCircles.one]
  by_cases p : x = T.hub
  · subst x
    by_cases q : y = T.hub
    · subst y
      simp [label3,F.irrefl]
    · by_cases e : F.edge T.hub y <;> simp [label3,q,e]
  · rw [T.other_iff p]
    by_cases q : y = T.hub
    · subst y
      by_cases e : F.edge T.hub x <;> simp [label3,p,e]
    · by_cases e : F.edge T.hub x <;> by_cases u : F.edge T.hub y <;> simp [label3,p,q,e,u]

lemma total_le (p : 1/3 ≤ T.c) : T.a + T.b ≤ 2/3 := by
  unfold c at p
  linarith only [p]

end Star

end Family
end Tori
end EquivariantThinning
