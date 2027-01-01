module

public import SeedRefresh

@[expose] public section

/-! # Measurable symmetric keys and the adjacency of repeated keys -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


variable {n : ℕ}

def depth (t : Tags n) : ℕ := ∑ i, ∑ j, ⌈1 / |t i - t j|⌉₊

def key (t : Tags n) : Key := (n, depth t, ⌊(depth t : ℝ) * ∑ i, t i⌋)

lemma depth_meas : Measurable (depth (n := n)) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_const.div ((show Measurable (fun t : Tags n => t i - t j) by
    fun_prop).norm)).nat_ceil

lemma key_meas : Measurable (key (n := n)) := by
  have m : Measurable (fun t : Tags n => (depth t : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp depth_meas
  exact measurable_const.prodMk (depth_meas.prodMk
    ((m.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).floor))

lemma depth_perm (t : Tags n) (π : Perm n) : depth (t ∘ π) = depth t := by
  unfold depth
  change (∑ i, ∑ j, ⌈1 / |t (π i) - t (π j)|⌉₊) = _
  refine Eq.trans ?_ (Equiv.sum_comp π (fun i => ∑ j, ⌈1 / |t i - t j|⌉₊))
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp π (fun j => ⌈1 / |t (π i) - t j|⌉₊)

lemma key_perm (t : Tags n) (π : Perm n) : key (t ∘ π) = key t := by
  simp only [key,depth_perm,comp_apply,Equiv.sum_comp π t]

lemma gap {t : Tags n} {i j : Fin n} (h : t i < t j) :
    1 ≤ (depth t : ℝ) * (t j - t i) := by
  have a : ⌈1 / |t j - t i|⌉₊ ≤ depth t := by
    apply le_trans (b := ∑ k, ⌈1 / |t j - t k|⌉₊)
    · exact Finset.single_le_sum (f := fun k => ⌈1 / |t j - t k|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    · exact Finset.single_le_sum (f := fun k => ∑ l, ⌈1 / |t k - t l|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [abs_of_pos (sub_pos.mpr h)] at a
  exact (div_le_iff₀ (sub_pos.mpr h)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr a))

def skipAt {S : Type*} (x : Tuple S (n+1)) (i : Fin (n+1)) := x ∘ i.succAbove

lemma skipAt_sum (t : Tags (n+1)) (i : Fin (n+1)) : ∑ j, skipAt t i j = ∑ j, t j - t i :=
  eq_sub_of_add_eq' (Fin.sum_univ_succAbove t i).symm

/-- The two omitted tags of a repeated key have no third tag in between. -/
theorem separated {t : Tags (n+1)} {a b c : Fin (n+1)}
    (hab : t a < t b) (hbc : t b < t c) : key (skipAt t a) ≠ key (skipAt t c) := by
  intro e
  have h : depth (skipAt t a) = depth (skipAt t c) := congrArg (fun p : Key => p.2.1) e
  have f : ⌊(depth (skipAt t a) : ℝ) * ∑ i, skipAt t a i⌋ =
      ⌊(depth (skipAt t c) : ℝ) * ∑ i, skipAt t c i⌋ := congrArg (fun p : Key => p.2.2) e
  rw [← h,skipAt_sum,skipAt_sum] at f
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (show b ≠ a from ne_of_apply_ne t hab.ne')
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq
    (show c ≠ a from ne_of_apply_ne t (hab.trans hbc).ne')
  have l := gap (t := skipAt t a) (i := i) (j := j) (by simpa [skipAt,hi,hj] using hbc)
  simp only [skipAt,comp_apply,hi,hj] at l
  let d : ℝ := depth (skipAt t a)
  have u := Int.lt_floor_add_one (d * ((∑ i, t i) - t a))
  rw [f] at u
  have dn : 0 ≤ d := Nat.cast_nonneg _
  change 1 ≤ d * (t c - t b) at l
  nlinarith [Int.floor_le (d * ((∑ i, t i) - t c))]

end Roles
end FinitePoissonSplitting
