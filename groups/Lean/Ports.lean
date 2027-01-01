module

public import Transfers
public import CloudRule
public import Endpoint
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-!
# Indexing the two outputs of each decision

A count decision is a pair of complementary counts, encoded by the
first count. With a permutation of the input labels, take an initial
segment on one side and a final segment on the other.
-/
open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

abbrev Slot (n : ℕ) := Fin (n+1)

structure Side (n : ℕ) where
  size : Slot n ≃ Slot n
  port : ∀ k, Port (size k) n

variable {n : ℕ} {S : Type*}

structure Partners (L R : Side n) : Prop where
  total : ∀ k, (L.size k).val + (R.size k).val = n
  apart : ∀ k, Apart (L.port k) (R.port k)
  cover : ∀ k (a : Fin n), (∃ i, L.port k i = a) ∨ ∃ j, R.port k j = a

def initial (n : ℕ) : Side n where
  size := Equiv.refl _
  port k := ⟨Fin.castLE (Nat.le_of_lt_succ k.isLt),Fin.castLE_injective _⟩

def trailing (k : Slot n) : Port (n-k.val) n :=
  ⟨fun j => ⟨k.val+j.val, by omega⟩,fun _ _ he =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun a : Fin n => a.val) he))⟩

def terminal (n : ℕ) : Side n where
  size := ⟨fun k => ⟨n-k.val,by omega⟩,fun k => ⟨n-k.val,by omega⟩,
    fun k => Fin.ext (by dsimp; omega),fun k => Fin.ext (by dsimp; omega)⟩
  port k := trailing k

lemma initial_terminal (n : ℕ) : Partners (initial n) (terminal n) := by
  constructor
  · intro k
    change k.val + (n-k.val) = n
    omega
  · intro k i j h
    have eq : i.val = k.val + j.val := congrArg Fin.val h
    have hi : i.val < k.val := i.isLt
    omega
  · intro k a
    by_cases ha : a.val < k.val
    · exact Or.inl ⟨⟨a.val,ha⟩,rfl⟩
    exact Or.inr ⟨⟨a.val-k.val,by change _ < n-k.val; omega⟩,
      Fin.ext (show k.val + (a.val-k.val) = a.val by omega)⟩

namespace Partners

variable {L R : Side n} (H : Partners L R)

lemma swap (H : Partners L R) : Partners R L :=
  ⟨fun k => (Nat.add_comm _ _).trans (H.total k),fun k => (H.apart k).symm,
    fun k a => (H.cover k a).symm⟩

include H

lemma remaining (k : Slot n) : (R.size k).val = n - (L.size k).val := by
  have := H.total k
  omega

lemma fold (t : Table) :
    ∑ k, t (L.size k) (R.size k) = diag t n := by
  calc
    _ = ∑ k, t (L.size k) (n - (L.size k).val) :=
      Finset.sum_congr rfl (fun k _ => by rw [H.remaining k])
    _ = ∑ k : Slot n, t k (n-k.val) := Equiv.sum_comp L.size (fun k => t k (n-k.val))
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => t k (n-k)) (n+1)

end Partners

def Allocated (a b c : Cloud S) : Prop :=
  ∀ z : S, (z ∈ a.pts ↔ z ∈ b.pts ∨ z ∈ c.pts) ∧ (z ∈ b.pts → z ∉ c.pts)

lemma Allocated.keep (a : Cloud S) : Allocated a a ∅ := by
  intro z
  simp

lemma ports_allocate {L R : Side n} (H : Partners L R) (k : Slot n)
    {x : Tuple S n} (hx : Injective x) :
    Allocated (sample x) (sample (x ∘ L.port k)) (sample (x ∘ R.port k)) := by
  intro z
  rw [mem_sample hx,mem_sample (hx.comp (L.port k).injective),
    mem_sample (hx.comp (R.port k).injective)]
  constructor
  · constructor
    · rintro ⟨a,rfl⟩
      rcases H.cover k a with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨_,rfl⟩|⟨_,rfl⟩) <;> exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩ ⟨j,he⟩
    exact H.apart k i j (hx he.symm)

lemma sample_full {i : ℕ} (e : Port i n) (hi : i = n) (x : Tuple S n) :
    sample (x ∘ e) = sample x := by
  subst i
  let π : Perm n := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  exact sample_perm π x

end PoissonGroups
