module

public import RepairExchange

@[expose] public section

/-!
# The exchange restores every test of the retained labels
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

structure Observes (V : (I → L) → Proper I → ℝ) : Prop where
  same : ∀ x y s, (∀ i ∈ s.val, x i = y i) → V x s = V y s
  swap : ∀ x i j s, V (x ∘ Equiv.swap i j) (swapSet i j s) = V x s

variable {V : (I → L) → Proper I → ℝ}

omit [Fintype L] in
lemma unchanged (h : Observes V) (x : Plain I c) (s : Proper I) {i} (e : i ∉ s.val) :
    V (fresh x i) s = V x.val s :=
  h.same _ _ _ fun j hj => fresh_other _ (by rintro rfl; contradiction)

omit [Fintype L] in
lemma substitute (h : Observes V) (x : Plain I c) (s : Proper I) {i j : I}
    (nj : j ∉ s.val) :
    V (fresh x j) (swapSet i j s) = V (fresh x i) s := by
  rw [← h.swap (fresh x i) i j s]
  apply h.same
  intro k hk
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hk
  change fresh x j (Equiv.swap i j t) = fresh x i (Equiv.swap i j (Equiv.swap i j t))
  rw [Equiv.swap_apply_self]
  by_cases e : t = i
  · subst t
    rw [Equiv.swap_apply_left,fresh_at,fresh_at]
  have a : t ≠ j := by rintro rfl; contradiction
  rw [Equiv.swap_apply_of_ne_of_ne e a,fresh_other x a,fresh_other x e]

lemma elementary (y : I → L) (s t : Proper I) (V : (I → L) → Proper I → ℝ) :
    (∑ z, ∑ b, unitAt y z * (unitAt s b - unitAt t b) * V z b) = V y s - V y t := by
  have e (a : Proper I) : ∑ b, unitAt a b * V y b = V y a := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [show unitAt a a = 1 from ite_eq_left rfl,one_mul]
    · intro b _ ne
      rw [show unitAt a b = 0 from ite_eq_right ne,zero_mul]
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp only [show unitAt y y = 1 from ite_eq_left rfl,one_mul,sub_mul,
      Finset.sum_sub_distrib,e]
  · intro z _ ne
    simp only [show unitAt y z = 0 from ite_eq_right ne,zero_mul,Finset.sum_const_zero]

theorem exchange_restore (h : Observes V) (x : Plain I c) (s r : Proper I) :
    (∑ y, ∑ b, exchange x s r y b * V y b) = V x.val r - V x.val s := by
  by_cases e : gap r ∈ s.val
  · simp only [exchange,ite_eq_left e,add_mul,Finset.sum_add_distrib,elementary,
      unchanged h x r (gap_notin r),unchanged h x s (gap_notin s),substitute h x s (gap_notin s)]
    ring
  · simp only [exchange,ite_eq_right e,add_zero,elementary,
      unchanged h x r (gap_notin r),unchanged h x s e]

end EquivariantThinning.Tori.Late.Repair
