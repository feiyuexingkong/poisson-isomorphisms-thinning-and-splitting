module

public import SegmentSymmetry

@[expose] public section

/-! # The extraction rule commutes pointwise with spatial reflection -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


def mirror (φ : E → E) (x : ℤ → E) (i : ℤ) := φ (x (-i-1))

variable {φ : E → E} {L R : Set E}

lemma hit_flip (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) (x : ℕ → E) (n : ℕ) :
    φ ∘ x ∈ hit L R n ↔ x ∈ hit R L n := by
  change (x n ∈ φ ⁻¹' R ∧ x (n+1) ∈ φ ⁻¹' L) ↔ _
  rw [a,b]
  rfl

open Classical in
lemma cut_flip (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) (x : ℕ → E) :
    cut L R (φ ∘ x) = cut R L x := by
  have v (n : ℕ) : (φ ∘ x ∈ hit L R n ∨ φ ∘ x ∈ missed L R) ↔
      (x ∈ hit R L n ∨ x ∈ missed R L) := by
    apply or_congr (hit_flip a b x n)
    exact forall_congr' fun k => not_congr (hit_flip a b x k)
  have eq : stop L R (φ ∘ x) = stop R L x :=
    le_antisymm (Nat.find_min' _ ((v _).mpr (Nat.find_spec (found R L x))))
      (Nat.find_min' _ ((v _).mp (Nat.find_spec (found L R (φ ∘ x)))))
  rw [cut,cut,eq]

lemma iterate_flip (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) (x : ℕ → E) (n : ℕ) :
    (remain L R)^[n] (φ ∘ x) = φ ∘ (remain R L)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,remain,remain,cut_flip a b]
    rfl

lemma pieces_flip (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) (x : ℕ → E) (n : ℕ) :
    pieces L R (φ ∘ x) n = relabel φ (pieces R L x n) := by
  rw [pieces,pieces,iterate_flip a b,take,cut_flip a b]
  rfl

lemma halves_mirror (φ : E → E) (x : ℤ → E) :
    halves (mirror φ x) = (φ ∘ (halves x).2,φ ∘ (halves x).1) := by
  apply Prod.ext
  · funext i
    change φ (x (-Int.negSucc i-1)) = φ (x (i:ℤ))
    congr 2
    omega
  funext i
  change φ (x (-(i:ℤ)-1)) = φ (x (Int.negSucc i))
  congr 2
  omega

theorem records_reflection (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) (x : ℤ → E) :
    records L R (mirror φ x) = mirror (reflected φ) (records L R x) := by
  funext i
  cases i with
  | ofNat n =>
    rw [mirror,show -(Int.ofNat n)-1 = Int.negSucc n by
      change -(n:ℤ)-1 = _;omega]
    change pieces L R (halves (mirror φ x)).2 n =
      backward (relabel φ (backward (pieces R L (halves x).1 n)))
    rw [halves_mirror]
    rw [show relabel φ (backward (pieces R L (halves x).1 n)) =
      backward (relabel φ (pieces R L (halves x).1 n)) from rfl,backward_twice]
    exact pieces_flip a b _ n
  | negSucc n =>
    rw [mirror,show -(Int.negSucc n)-1 = Int.ofNat n by
      change _ = (n:ℤ);omega]
    change backward (pieces R L (halves (mirror φ x)).1 n) =
      backward (relabel φ (pieces L R (halves x).2 n))
    rw [halves_mirror]
    exact congrArg backward (pieces_flip b a _ n)

end RenewalSymmetry.Segment
