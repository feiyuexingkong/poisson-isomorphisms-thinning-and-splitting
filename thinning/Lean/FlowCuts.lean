module

public import FiniteFlow

@[expose] public section

/-!
# The forced-mass cut formula

A set of destinations receives at least the mass of the rows forced
into it. At a balanced allocation the set of destinations with positive
excess attains equality. This proves both the exact feasibility test and
the optimal total variation formula.
-/
open Set
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Flow

variable {R I : Type*} [Fintype R] [Fintype I]
variable {p : R → ℝ} {A : R → I → Prop} {M : R → I → ℝ} {q : I → ℝ}

def forced (p : R → ℝ) (A : R → I → Prop) (B : Finset I) :=
  ∑ r, if ∀ i, A r i → i ∈ B then p r else 0

def cut (p : R → ℝ) (A : R → I → Prop) (q : I → ℝ) (B : Finset I) :=
  forced p A B - ∑ i ∈ B, q i

def difference (w q : I → ℝ) (B : Finset I) :=
  (∑ i ∈ B, w i) - ∑ i ∈ B, q i

def worst (u : Finset I → ℝ) := Finset.univ.sup' Finset.univ_nonempty u

def defect (p : R → ℝ) (A : R → I → Prop) (q : I → ℝ) := worst (cut p A q)

def tv (w q : I → ℝ) := worst (difference w q)

def positive (M : R → I → ℝ) (q : I → ℝ) :=
  Finset.univ.filter fun i => 0 < excess M q i

lemma worst_le {u : Finset I → ℝ} {d : ℝ} (h : ∀ B, u B ≤ d) : worst u ≤ d :=
  Finset.sup'_le _ _ fun B _ => h B

lemma le_worst (u : Finset I → ℝ) (B : Finset I) : u B ≤ worst u :=
  Finset.le_sup' u (Finset.mem_univ B)

lemma Allocation.total (h : Allocation p A M) :
    ∑ i, load M i = ∑ r, p r := by
  unfold load
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => h.row r

omit [Fintype R] in
lemma Allocation.forced_row (h : Allocation p A M) (B : Finset I) (r : R)
    (forced : ∀ i, A r i → i ∈ B) :
    ∑ i ∈ B, M r i = p r := by
  rw [← h.row r]
  exact Finset.sum_subset (Finset.subset_univ B) (fun i _ ne => h.forbid r i (mt (forced i) ne))

lemma Allocation.forced_le (h : Allocation p A M) (B : Finset I) :
    forced p A B ≤ ∑ i ∈ B, load M i := by
  unfold forced load
  rw [Finset.sum_comm (s := B)]
  refine Finset.sum_le_sum fun r _ => ?_
  split
  · rename_i a
    exact (h.forced_row B r a).ge
  · exact Finset.sum_nonneg fun i _ => h.nonneg r i

lemma Balanced.tight (b : Balanced A q M) (h : Allocation p A M) :
    forced p A (positive M q) = ∑ i ∈ positive M q, load M i := by
  unfold forced load
  rw [Finset.sum_comm (s := positive M q)]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · rename_i a
    exact (h.forced_row _ r a).symm
  · rename_i ne
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    refine le_antisymm (le_of_not_gt fun pos => ne ?_) (h.nonneg _ _)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (b r i j pos hj)⟩

lemma positive_max (M : R → I → ℝ) (q : I → ℝ) (B : Finset I) :
    difference (load M) q B ≤ difference (load M) q (positive M q) := by
  rw [difference,difference,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  change ∑ i ∈ B, excess M q i ≤ ∑ i ∈ positive M q, excess M q i
  calc
    _ ≤ ∑ i ∈ B, max (excess M q i) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ i, max (excess M q i) 0 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)
    _ = _ := by
      rw [positive,Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        split
        · rename_i e
          exact max_eq_left e.le
        · rename_i e
          exact max_eq_right (le_of_not_gt e)

lemma lower (q : I → ℝ) (h : Allocation p A M) : defect p A q ≤ tv (load M) q := by
  refine worst_le fun B => le_trans ?_ (le_worst _ B)
  exact sub_le_sub (h.forced_le B) le_rfl

lemma optimal (h : Allocation p A M) (b : Balanced A q M) :
    tv (load M) q = defect p A q := by
  refine le_antisymm (worst_le fun B => ?_) (lower q h)
  refine (positive_max M q B).trans ?_
  rw [difference,← b.tight h]
  exact le_worst (cut p A q) _

theorem cut_formula (hp : ∀ r, 0 ≤ p r) (ha : ∀ r, ∃ i, A r i) (q : I → ℝ) :
    IsLeast {d | ∃ M, Allocation p A M ∧ tv (load M) q = d} (defect p A q) := by
  obtain ⟨M,h,b⟩ := balanced_exists hp ha q
  refine ⟨⟨M,h,optimal h b⟩,?_⟩
  rintro _ ⟨N,n,rfl⟩
  exact lower q n

theorem exact_iff (hp : ∀ r, 0 ≤ p r) (ha : ∀ r, ∃ i, A r i)
    (total : ∑ r, p r = ∑ i, q i) :
    (∃ M, Allocation p A M ∧ load M = q) ↔
      ∀ B, forced p A B ≤ ∑ i ∈ B, q i := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact h.forced_le
  · intro all
    obtain ⟨M,h,b⟩ := balanced_exists hp ha q
    have z : tv (load M) q ≤ 0 := by
      rw [optimal h b]
      exact worst_le fun B => sub_nonpos.mpr (all B)
    have l (i : I) : load M i ≤ q i := by
      have e := (le_worst (difference (load M) q) {i}).trans z
      simpa [difference] using e
    refine ⟨M,h,funext fun i => le_antisymm (l i) (le_of_not_gt fun e => ?_)⟩
    have t := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => l j)
      ⟨i,Finset.mem_univ _,e⟩
    exact t.ne (h.total.trans total)

end Flow
end EquivariantThinning
