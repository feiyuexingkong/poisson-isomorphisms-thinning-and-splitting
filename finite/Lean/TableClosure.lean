module

public import Regroup
public import PoissonTails

@[expose] public section

/-! # Recovering two unspecified columns from total mass and first moments -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {t : Table} {a b c : ℝ} {g : ℕ → ℝ}

lemma project_sum (h : ∀ i j, 0 ≤ t i j)
    (r : ∀ i, HasSum (t i) (g i)) (u : HasSum g c) : HasSum (diag t) c := by
  have s : Summable (fun z : ℕ × ℕ => t z.1 z.2) :=
    (summable_prod_of_nonneg (fun z => h _ _)).mpr
      ⟨fun i => (r i).summable, u.summable.congr fun i => (r i).tsum_eq.symm⟩
  have e := diag_sum (T := t) s
  rw [s.tsum_prod] at e
  simpa only [fun i => (r i).tsum_eq,u.tsum_eq] using e

lemma project_weight (h : ∀ i j, 0 ≤ t i j)
    (r : ∀ i, HasSum (t i) (g i)) (u : HasSum (fun i : ℕ => (i:ℝ) * g i) c) :
    HasSum (diag (fun i j => (i:ℝ) * t i j)) c :=
  project_sum (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h _ _))
    (fun i => (r i).mul_left (i:ℝ)) u

lemma first_add (t : Table) (n : ℕ) :
    diag (fun i j => (i:ℝ) * t i j) n + diag (fun j i => (j:ℝ) * t i j) n =
    n * diag t n := by
  rw [← diag_flip (fun j i => (j:ℝ) * t i j),diag,diag,diag,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem two_missing (h : ∀ i j, 0 ≤ t i j) (r : ∀ i, HasSum (t i) (mass a i))
    (d : ∀ n, diag t n = mass (a+b) n)
    (m : ∀ j, j ≠ 0 → j ≠ 2 → HasSum (fun i => t i j) (mass b j)) :
    ∀ j, HasSum (fun i => t i j) (mass b j) := by
  let g (j : ℕ) := ∑' i, t i j
  have z (j) : HasSum (fun i => t i j) (g j) := by
    have w (i) : t i j ≤ mass a i :=
      ((r i).summable.le_tsum j (fun _ _ => h _ _)).trans_eq (r i).tsum_eq
    exact (Summable.of_nonneg_of_le (fun _ => h _ _) w (mass_summable a)).hasSum

  have w (j) (x : j ≠ 0) (y : j ≠ 2) : g j = mass b j := (z j).unique (m j x y)
  let x := g 0 - mass b 0
  let y := g 2 - mass b 2
  have sg : HasSum g (1+x+y) := by
    refine (((mass_hasSum b).add (hasSum_ite_eq (0:ℕ) x)).add
      (hasSum_ite_eq (2:ℕ) y)).congr_fun fun j => ?_
    by_cases p : j = 0
    · subst j; simp [x]
    by_cases q : j = 2
    · subst j; simp [y]
    simp [p,q,w j p q]
  have tg : HasSum (fun i : ℕ => (i:ℝ) * g i) (b+2*y) := by
    refine ((mass_mean b).add (hasSum_ite_eq (2:ℕ) (2*y))).congr_fun fun j => ?_
    by_cases p : j = 0
    · subst j; simp
    by_cases q : j = 2
    · subst j; norm_num [y];ring
    simp [q,w j p q]
  have l := project_sum (t := fun j i => t i j) (fun _ _ => h _ _) z sg
  have u := project_weight h r (mass_mean a)
  have v := project_weight (t := fun j i => t i j) (fun _ _ => h _ _) z tg
  have k : HasSum (mass (a+b)) (1+x+y) :=
    l.congr_fun fun n => ((diag_flip t n).trans (d n)).symm
  have p : HasSum (fun n : ℕ => (n:ℝ) * mass (a+b) n) (a+(b+2*y)) := by
    refine (u.add v).congr_fun fun n => ?_
    rw [← d]
    exact (first_add t n).symm
  have e := k.unique (mass_hasSum _)
  have f := p.unique (mass_mean _)
  unfold x y at e
  unfold y at f
  intro j
  by_cases q : j = 0
  · subst j; rw [show mass b 0=g 0 by linarith]; exact z 0
  by_cases u : j = 2
  · subst j; rw [show mass b 2=g 2 by linarith]; exact z 2
  exact m j q u

end Closing
end FinitePoissonSplitting
