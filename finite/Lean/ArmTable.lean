module

public import ArmSystem

@[expose] public section

/-! # The projected masses of the three-arm tail -/
open Real Set PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Arms

variable {a b : ℝ} {L : Layout} {i j n : ℕ} {z : ℕ → ℝ}

def wing (L : Layout) (a b : ℝ) (z : ℕ → ℝ) : Table := fun i j =>
  if L.cut ≤ i ∧ j = 1 then arm L a b z i else 0

def center (L : Layout) (z : ℕ → ℝ) : Table := fun i j => part L.cut L.h i z (i+j)

def table (L : Layout) (a b : ℝ) (z : ℕ → ℝ) : Table := fun i j =>
  wing L a b z i j + wing L.swap b a z j i + center L z i j

lemma center_flip (L : Layout) (z : ℕ → ℝ) (i j : ℕ) :
    center L.swap z j i = center L z i j := by
  unfold center part
  have e : (L.swap.cut < j+i ∧ L.swap.h (j+i) = j) ↔
      (L.cut < i+j ∧ L.h (i+j) = i) := by
    simp only [Layout.swap,add_comm j i]
    exact and_congr_right fun p => by have := L.counts (i+j) p; omega
  rw [if_congr e (by rw [add_comm j i]) rfl]

lemma table_flip (L : Layout) (a b : ℝ) (z : ℕ → ℝ) (i j : ℕ) :
    table L.swap b a z j i = table L a b z i j := by
  rw [table,table,center_flip,add_comm (wing L.swap _ _ _ _ _)]
  rfl

lemma zero_low (a b : ℝ) (z : ℕ → ℝ) (h : i+j ≤ L.cut) :
    table L a b z i j = 0 := by
  rw [table,wing,wing,center,part]
  change (if L.cut ≤ i ∧ j = 1 then _ else _) + (if L.cut ≤ j ∧ i = 1 then _ else _) + _ = _
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),zero_add,zero_add]

lemma zero_axis (L : Layout) (a b : ℝ) (z : ℕ → ℝ) (j : ℕ) :
    table L a b z 0 j = 0 := by
  have l := L.low
  have u : ¬(L.cut < 0+j ∧ L.h (0+j) = 0) := by
    rintro ⟨p,e⟩
    have := L.left _ p
    omega
  rw [table,wing,wing,center,part,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right u,zero_add,zero_add]

lemma wing_diag (L : Layout) (a b : ℝ) (z : ℕ → ℝ) (hi : L.cut ≤ i) :
    diag (wing L a b z) (i+1) = arm L a b z i := by
  rw [diag,Finset.sum_eq_single i]
  · rw [wing,ite_eq_left ⟨hi,by omega⟩]
  · intro j _ hj
    exact ite_eq_right (by omega)
  · simp

lemma center_diag (L : Layout) (z : ℕ → ℝ) (hn : L.cut < n) :
    diag (center L z) n = z n := by
  have v := L.counts n hn
  rw [diag,Finset.sum_eq_single (L.h n)]
  · rw [center,part,Nat.add_sub_of_le (by omega),ite_eq_left ⟨hn,rfl⟩]
  · intro j hj e
    have a := Finset.mem_range.mp hj
    rw [center,part,Nat.add_sub_of_le (by omega),ite_eq_right (by simp [Ne.symm e])]
  · intro e
    exact (e (Finset.mem_range.mpr (by omega))).elim

lemma center_row (L : Layout) (i : ℕ) (p : ∀ n, 0 ≤ z n) (s : Summable z) :
    HasSum (center L z i) (spread L.cut L.h i z) := by
  have h : HasSum (fun j => part L.cut L.h i z (j+i)) (spread L.cut L.h i z) := by
    have d : (∑ n ∈ Finset.range i, part L.cut L.h i z n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      refine ite_eq_right ?_
      rintro ⟨f,e⟩
      have := L.counts n f
      have u := Finset.mem_range.mp hn
      omega
    rw [hasSum_nat_add_iff,d,add_zero]
    exact part_sum p s
  exact h.congr_fun fun j => by rw [center,add_comm]

lemma table_row (a b : ℝ) (L : Layout) (i : ℕ) (hi : i ≠ 1) (p : ∀ n, 0 ≤ z n)
    (s : Summable z) :
    HasSum (table L a b z i)
      (if L.cut ≤ i then Q a b i else spread L.cut L.h i z) := by
  have r := center_row L i p s
  split
  · next e =>
    have h := (hasSum_ite_eq (1:ℕ) (arm L a b z i)).add r
    rw [arm,sub_add_cancel] at h
    exact h.congr_fun fun j => by simp [table,wing,e,hi,arm]
  · next e =>
    exact r.congr_fun fun j => by simp [table,wing,e,hi]

namespace Plan

variable (T : Plan a b L)

lemma summable (T : Plan a b L) : Summable T.z :=
  Summable.of_nonneg_of_le T.nonneg T.bound (expTerm_summable _)

lemma entry_nonneg (i j : ℕ) : 0 ≤ table L a b T.z i j := by
  rw [table]
  refine add_nonneg (add_nonneg ?_ ?_) (part_nonneg T.nonneg _)
  · unfold wing
    split
    · next e => exact T.axisL _ e.1
    · exact le_rfl
  · unfold wing
    split
    · next e => exact T.axisR _ e.1
    · exact le_rfl

lemma diagonal (hn : L.cut < n) : diag (table L a b T.z) n = P a b n := by
  obtain _|i := n
  · omega
  have t : L.cut ≤ i := by omega
  unfold table
  rw [diag_add,diag_add,diag_flip (wing L.swap b a T.z),wing_diag L _ _ _ t,wing_diag L.swap _ _ _ t,
    center_diag _ _ hn]
  linarith [T.conserve _ t]

lemma row (hi : i ≠ 1) :
    HasSum (table L a b T.z i)
      (if L.cut ≤ i then Q a b i else spread L.cut L.h i T.z) :=
  table_row a b L i hi T.nonneg T.summable

lemma col (hj : j ≠ 1) :
    HasSum (fun i => table L a b T.z i j)
      (if L.cut ≤ j then Q b a j else spread L.cut L.g j T.z) :=
  (table_row b a L.swap j hj T.nonneg T.summable).congr_fun
    fun _ => (table_flip _ _ _ _ _ _).symm

end Plan
end Arms
end FinitePoissonSplitting
