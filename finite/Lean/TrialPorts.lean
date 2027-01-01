module

public import TrialMask

@[expose] public section

/-!
# Candidate positions for the pair and triple tests

In an ordinary split use a permutation that sends two of the marked
coordinates to opposite ends of the list. This works simultaneously
for every proper split size.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {n m j : ℕ} {S : Type*}

structure Candidate (S : Type*) {n : ℕ} (L R : Side n) (m : ℕ) where
  idx : Slot n
  e : Port m n
  dim : (L.size idx).val = m
  owns : ∀ x : Tuple S n, sample (x ∘ L.port idx) = sample (x ∘ e)
  other : Apart e (R.port idx)
  σ : Perm n
  hideL : ∀ k, 0 < (R.size k).val →
    ∃ i, ∀ a, L.port k a ≠ (e.trans σ.toEmbedding) i
  hideR : ∀ k, 0 < (L.size k).val →
    ∃ i, ∀ a, R.port k a ≠ (e.trans σ.toEmbedding) i

def reindex (d : Port j n) (h : j = m) : Port m n :=
  (finCongr h.symm).toEmbedding.trans d

lemma reindex_owns (d : Port j n) (h : j = m) (x : Tuple S n) :
    sample (x ∘ d) = sample (x ∘ reindex d h) := by
  subst m
  rfl

lemma hide_initial (d : Port m n) {i : Fin m} (hi : (d i).val = n-1)
    (k : Slot n) (hk : 0 < ((terminal n).size k).val) :
    ∃ i, ∀ a, (initial n).port k a ≠ d i := by
  refine ⟨i,fun a h => ?_⟩
  have t : a.val = (d i).val := congrArg Fin.val h
  have l : a.val < k.val := a.isLt
  change 0 < n-k.val at hk
  omega

lemma hide_terminal (d : Port m n) {i : Fin m} (hi : (d i).val = 0)
    (k : Slot n) (hk : 0 < ((initial n).size k).val) :
    ∃ i, ∀ a, (terminal n).port k a ≠ d i := by
  refine ⟨i,fun a h => ?_⟩
  have t : k.val + a.val = (d i).val := congrArg Fin.val h
  change 0 < k.val at hk
  omega

def pair (S : Type*) (hn : 4 ≤ n) : Candidate S (initial n) (terminal n) 2 := by
  let k : Slot n := ⟨2,by omega⟩
  let e : Port 2 n := (initial n).port k
  let y : Fin n := ⟨n-1,by omega⟩
  let σ : Perm n := Equiv.swap (e 1) y
  refine ⟨k,e,rfl,fun _ => rfl,(initial_terminal n).apart k,σ,?_,?_⟩
  · have t : σ (e 1) = y := Equiv.swap_apply_left _ _
    refine hide_initial (e.trans σ.toEmbedding) (i := 1) ?_
    change (σ (e 1)).val = _
    rw [t]
  · have f : e 0 ≠ y := by
      intro w
      have : 0 = n-1 := congrArg Fin.val w
      omega
    have t : σ (e 0) = e 0 :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide)) f
    refine hide_terminal (e.trans σ.toEmbedding) (i := 0) ?_
    change (σ (e 0)).val = _
    rw [t]
    rfl

def triple (S : Type*) (hn : 4 ≤ n) : Candidate S (terminal n) (initial n) 3 := by
  let k : Slot n := ⟨n-3,by omega⟩
  have dim : ((terminal n).size k).val = 3 := by change n-(n-3) = 3; omega
  let e : Port 3 n := reindex ((terminal n).port k) dim
  let y : Fin n := ⟨0,by omega⟩
  let σ : Perm n := Equiv.swap (e 0) y
  refine ⟨k,e,dim,reindex_owns _ dim,?_,σ,?_,?_⟩
  · intro i a
    exact ((initial_terminal n).apart k a ((finCongr dim.symm) i)).symm
  · have t : σ (e 0) = y := Equiv.swap_apply_left _ _
    refine hide_terminal (e.trans σ.toEmbedding) (i := 0) ?_
    change (σ (e 0)).val = _
    rw [t]
  · have f : e 2 ≠ y := by
      intro w
      have : n-3+2 = 0 := congrArg Fin.val w
      omega
    have t : σ (e 2) = e 2 :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide)) f
    refine hide_initial (e.trans σ.toEmbedding) (i := 2) ?_
    change (σ (e 2)).val = _
    rw [t]
    change n-3+2 = n-1
    omega

lemma pair_val (S : Type*) (h : 4 ≤ n) : (pair S h).idx.val = 2 := rfl
lemma triple_val (S : Type*) (h : 4 ≤ n) : (triple S h).idx.val = n-3 := rfl

end Trial
end FinitePoissonSplitting
