module

public import TripleMean

@[expose] public section

/-! # A deterministic implementation of the triple contest -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {α β N : ℝ}
  {U : Set (Cloud S)} {A B : Fin 3 → ℝ}

namespace PairTypes

def first : Port 2 3 := (initial 3).port 2
def last : Port 2 3 := (terminal 3).port 1
def exchange : Perm 3 := Equiv.swap 1 2
def rotate : Perm 3 := (Equiv.swap 0 1) * (Equiv.swap 1 2)
def second : Port 2 3 := first.trans exchange.toEmbedding
def fourth : Port 2 3 := second.trans rotate.toEmbedding

variable [IsProbabilityMeasure ν] (D : PairTypes ν α β)

lemma opposite_gain (h : Contest α β N A B) (e f : Port 2 3) (x : Tuple S 3) :
    D.gain (send α β N A B A) e f x + D.gain (send α β N A B B) e f x +
    (D.gain (send α β N A B A) f e x + D.gain (send α β N A B B) f e x) = 2*N := by
  have flip (M : Fin 3 → Fin 3 → ℝ) :
      D.gain M f e x = D.gain (fun i j => M j i) e f x := by
    unfold gain
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [flip,flip]
  unfold gain
  simp only [← Finset.sum_add_distrib]
  have m : (∑ i, ∑ j, 2*N * ((D.mask i).view e x * (D.mask j).view f x)) = 2*N := by
    simp only [← Finset.mul_sum,D.view_sum,mul_one]
  refine Eq.trans ?_ m
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_mul,← add_mul,← add_mul,h.opposite]

lemma perm_gain (M : Fin 3 → Fin 3 → ℝ) (e f : Port 2 3) (p : Perm 3) (x : Tuple S 3) :
    (∑ q : Perm 3, D.gain M (e.trans p.toEmbedding) (f.trans p.toEmbedding) (perm q x)) =
      ∑ q : Perm 3, D.gain M e f (perm q x) :=
  Equiv.sum_comp (Equiv.mulRight p) (fun q : Perm 3 => D.gain M e f (perm q x))

lemma total_gain (h : Contest α β N A B) (x : Tuple S 3) :
    (∑ q : Perm 3, D.gain (send α β N A B A) first second (perm q x)) +
    (∑ q : Perm 3, D.gain (send α β N A B B) last fourth (perm q x)) = num 3 * N := by
  have r : last = first.trans rotate.toEmbedding := by ext i; fin_cases i <;> decide
  have t : first = second.trans exchange.toEmbedding := by ext i; fin_cases i <;> decide
  have sw (M : Fin 3 → Fin 3 → ℝ) :
      (∑ q : Perm 3, D.gain M second first (perm q x)) =
      ∑ q : Perm 3, D.gain M first second (perm q x) := by
    have a := D.perm_gain M first second exchange x
    rw [← t] at a
    exact a
  rw [r,fourth,D.perm_gain]
  have s := Finset.sum_congr (s₁ := (Finset.univ : Finset (Perm 3))) rfl
    (fun q _ => D.opposite_gain h first second (perm q x))
  simp only [Finset.sum_add_distrib,sw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  unfold num
  linarith

def contestWeight (N : ℝ) (A B : Fin 3 → ℝ) (k : Slot 3) (x : Tuple S 3) :=
  if k = 2 then D.gain (send α β N A B A) first second x
  else if k = 1 then D.gain (send α β N A B B) last fourth x else 0

def contestBatch (h : Contest α β N A B) : Batch S 3 N where
  w := D.contestWeight N A B
  meas k := by
    by_cases v : k = 2
    · subst k
      exact D.gain_meas _ _ _
    by_cases u : k = 1
    · subst k
      exact D.gain_meas _ _ _
    simp only [show D.contestWeight N A B k = (fun _ => 0) by
      funext y; simp [contestWeight,v,u]]
    exact measurable_const
  nonneg k x := by
    unfold contestWeight
    split
    · exact D.gain_nonneg (h.send_nonneg h.left) _ _ _
    split
    · exact D.gain_nonneg (h.send_nonneg h.right) _ _ _
    · exact le_rfl
  total x := by
    change (∑ k : Fin 4, ∑ q : Perm 3, D.contestWeight N A B k (perm q x)) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    norm_num [contestWeight]
    rw [add_comm]
    exact D.total_gain h x
  pos := h.pos

end PairTypes

variable [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

omit [NullSingletonClass ν] in
lemma Implements.skip {n : ℕ} {P : ℝ} {W : Batch S n P} {D : Decision ν ∅ n (Slot n)}
    (r : Implements W D) {L R : Side n} (H : Partners L R) (hn : 0 < n)
    (hu : MeasurableSet U) (k : Slot n) (hz : ∀ x, W.w k x = 0) :
    P * D.cell L U k = 0 := by
  by_cases v : (R.size k).val = 0
  · have e := H.eq_all v
    subst k
    rw [r.zero_cell L hu hn hz,mul_zero]
  rw [r.proper_cell H hu k (Nat.pos_of_ne_zero v)]
  simp [hz]

namespace PairTypes
variable (D : PairTypes ν α β) {H : Decision ν ∅ 3 (Slot 3)} {h : Contest α β N A B}

lemma split_sum (r : Implements (D.contestBatch h) H) {L R : Side 3} (p : Partners L R)
    (d : LabelRule S 3) (hu : MeasurableSet U) :
    outcome ν N (H.respond L d) U = N * H.cell L U 1 + N * H.cell L U 2 := by
  rw [outcome,H.response_integral L U d hu,Finset.mul_sum]
  change (∑ k : Fin 4, N * H.cell L U k) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  change N * H.cell L U 0 + (N * H.cell L U 1 + N * H.cell L U 2 + N * H.cell L U 3) = _
  rw [r.skip p (by decide) hu 0 (fun _ => rfl),r.skip p (by decide) hu 3 (fun _ => rfl),
    zero_add, add_zero]

lemma split_left (r : Implements (D.contestBatch h) H) (hu : MeasurableSet U) :
    outcome ν N (H.respond (initial 3) sample) U =
      avg α β B * base ν U 1 + avg α β A * base ν U 2 + D.bias A U := by
  rw [D.split_sum r (initial_terminal 3) sample hu,
    r.proper_cell (initial_terminal 3) hu 1 (by decide),
    r.proper_cell (initial_terminal 3) hu 2 (by decide)]
  have a := D.pair_gain h A hu (e := first) (f := second) (by decide)
  have b := D.single_gain h B hu (e := last) (f := fourth) (d := (initial 3).port 1)
    (by decide) (by decide) (by decide)
  exact (congrArg₂ (· + ·) b a).trans (add_assoc _ _ _).symm

lemma split_right (r : Implements (D.contestBatch h) H) (hu : MeasurableSet U) :
    outcome ν N (H.respond (terminal 3) (fun _ => ∅)) U =
      avg α β A * base ν U 1 + avg α β B * base ν U 2 + D.bias B U := by
  rw [D.split_sum r (initial_terminal 3).swap (fun _ => ∅) hu,
    r.proper_cell (initial_terminal 3).swap hu 1 (by decide),
    r.proper_cell (initial_terminal 3).swap hu 2 (by decide), add_comm]
  have b := D.pair_gain h B hu (e := last) (f := fourth) (by decide)
  have a := D.single_gain h A hu (e := first) (f := second) (d := (terminal 3).port 2)
    (by decide) (by decide) (by decide)
  exact (congrArg₂ (· + ·) a b).trans (add_assoc _ _ _).symm

end PairTypes

omit [MeasurableEq S] in
theorem contest_layer [StandardBorelSpace S] (h : Contest α β N A B) (D : PairTypes ν α β) :
    ∃ T : Outputs S 3,
      (∀ U, MeasurableSet U → outcome ν N T.f U =
        avg α β B * base ν U 1 + avg α β A * base ν U 2 + D.bias A U) ∧
      (∀ U, MeasurableSet U → outcome ν N T.g U =
        avg α β A * base ν U 1 + avg α β B * base ν U 2 + D.bias B U) := by
  obtain ⟨H,r⟩ := realize ν (D.contestBatch h)
  exact ⟨realized H,fun _ hu => D.split_left r hu,fun _ hu => D.split_right r hu⟩

end Trial
end FinitePoissonSplitting
