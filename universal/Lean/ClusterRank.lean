module

public import ClusterCenter

@[expose] public section

/-! # An open family with the desired vertex order

Ordering edges by their larger endpoint, then by their smaller one,
forces the lexicographic vertex labels used for the coordinate frame.
This stronger condition is only used for a positive-probability event.
-/
open Set Function Metric
noncomputable section
namespace UniversalPoisson.Clusters

variable {E : Type*} [MetricSpace E] {n : ℕ} {p : Fin n → E}

def Ranked (p : Fin n → E) : Prop :=
  ∀ i j k l, i < j → k < l → (j < l ∨ j = l ∧ i < k) →
    dist (p i) (p j) < dist (p k) (p l)

theorem Ranked.distinct (h : Ranked p) : Distinct p := by
  intro i j k l ij kl ne
  by_cases a : j < l ∨ j = l ∧ i < k
  · exact (h i j k l ij kl a).ne
  · have e : j ≠ l ∨ i ≠ k := by
      by_contra! g
      exact ne (Prod.ext g.2 g.1)
    exact (h k l i j kl ij (by omega)).ne'

theorem Ranked.cmp (h : Ranked p) {i j k l : Fin n} (ik : i ≠ k) (jl : j ≠ l)
    (e : max i k < max j l ∨ max i k = max j l ∧ min i k < min j l) :
    dist (p i) (p k) < dist (p j) (p l) := by
  rcases lt_or_gt_of_ne ik with a|a <;> rcases lt_or_gt_of_ne jl with b|b
  · rw [max_eq_right a.le,max_eq_right b.le,min_eq_left a.le,min_eq_left b.le] at e
    exact h i k j l a b e
  · rw [max_eq_right a.le,max_eq_left b.le,min_eq_left a.le,min_eq_right b.le] at e
    rw [dist_comm (p j)]
    exact h i k l j a b e
  · rw [max_eq_left a.le,max_eq_right b.le,min_eq_right a.le,min_eq_left b.le] at e
    rw [dist_comm (p i)]
    exact h k i j l a b e
  · rw [max_eq_left a.le,max_eq_left b.le,min_eq_right a.le,min_eq_right b.le] at e
    rw [dist_comm (p i),dist_comm (p j)]
    exact h k i l j a b e

theorem Ranked.ordered (h : Ranked p) (hn : 3 ≤ n) : Ordered p := by
  intro i j hij
  let k : Fin n := if i.val = 0 then
      if j.val = 1 then ⟨2,by omega⟩ else ⟨1,by omega⟩
    else ⟨0,by omega⟩
  have e : (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨
      (i.val = 0 ∧ 1 < j.val ∧ k.val = 1) ∨ (0 < i.val ∧ k.val = 0) := by
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 1
      · exact Or.inl ⟨hi,hj,by simp [k,hi,hj]⟩
      · exact Or.inr (Or.inl ⟨hi,by omega,by simp [k,hi,hj]⟩)
    · exact Or.inr (Or.inr ⟨by omega,by simp [k,hi]⟩)
  have ne : k ≠ i ∧ k ≠ j := by omega
  refine ⟨k,ne.1,ne.2,?_⟩
  intro l li lj
  apply h.cmp ne.1.symm lj.symm
  simp only [max_def,min_def]
  split_ifs <;> omega

theorem Ranked.shape (h : Ranked p) (hn : 3 ≤ n) (inj : Injective p)
    (b : ∀ i, dist (p i) (p ⟨0,by omega⟩) < 1/8) : Shape p := by
  refine ⟨inj,?_,h.distinct,h.ordered hn⟩
  intro i j
  let o : Fin n := ⟨0,by omega⟩
  have hi : dist (p i) (p o) < 1/8 := b i
  have hj : dist (p j) (p o) < 1/8 := b j
  linarith [dist_triangle (p i) (p o) (p j),dist_comm (p o) (p j)]

end UniversalPoisson.Clusters
