module

public import ReserveRows

@[expose] public section

/-!
# Equal-mass count vectors and their reserved masses
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

def length (z : I → ℕ) := ∑ i, z i

def weight (a : ℝ) (z : I → ℕ) := orbit m a (length z) / denominator z

def large (k : ℕ) (a : ℝ) (z : I → ℕ) :=
  if k ≤ length z then weight a z else 0

def booked (b : ℝ) : (I → ℕ) → ℝ :=
  Function.extend reserved (fun y : Many I => weight b y.val) 0

def free (a b : ℝ) (z : I → ℕ) := large 3 a z - booked b z

lemma weight_nonneg (ha : 0 ≤ a) (z : I → ℕ) : 0 ≤ weight a z := by
  refine div_nonneg ?_ (denominator_pos _).le
  unfold orbit
  positivity

lemma weight_pos (hm : 2 ≤ m) (ha : 0 < a) (z : I → ℕ) : 0 < weight a z :=
  div_pos (orbit_pos hm ha _) (denominator_pos _)

lemma large_nonneg (ha : 0 ≤ a) (k : ℕ) (z : I → ℕ) : 0 ≤ large k a z := by
  unfold large
  split
  · exact weight_nonneg ha _
  · exact le_rfl

lemma weight_eq {S : Type*} [MeasurableSpace S] {F : Family I S}
    (w : F.EqualWeights) (a : ℝ) : F.rowProb a = weight a := by
  funext z
  rw [F.row_formula w,weight,orbit,length,← mul_div_assoc,mul_one]

lemma reserved_len (y : Many I) : length (reserved y) = length y.val + 1 := sum_reserved y

lemma reserved_large (y : Many I) : 3 ≤ length (reserved y) :=
  (Nat.succ_le_succ y.property).trans_eq (reserved_len y).symm

lemma booked_eq (b : ℝ) (y : Many I) :
    booked b (reserved y) = weight b y.val :=
  reservation_injective.extend_apply _ _ _

lemma booked_zero (b : ℝ) {z : I → ℕ} (h : z ∉ range reserved) : booked b z = 0 :=
  Function.extend_apply' _ _ _ h

lemma booked_small (b : ℝ) {z : I → ℕ} (h : length z < 3) : booked b z = 0 :=
  booked_zero b (by rintro ⟨y,rfl⟩; exact h.not_ge (reserved_large y))

lemma free_small (a b : ℝ) {z : I → ℕ} (h : length z < 3) : free a b z = 0 := by
  rw [free,large,ite_eq_right h.not_ge,booked_small _ h,sub_zero]

structure Low (N : ℕ) (a b : ℝ) : Prop where
  card : 2 ≤ N
  pos : 0 < a
  small : a ≤ 1 / N
  nonneg : 0 ≤ b
  upper : b ≤ U a

lemma Low.booked_lt (h : Low m a b) (y : Many I) :
    booked b (reserved y) < weight a (reserved y) := by
  have i : y.val (chooseLabel y) ≤ ∑ j, y.val j :=
    Finset.single_le_sum (f := y.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have e := reserve h.pos (Bands.small h.card h.small) h.nonneg h.upper h.small _ y.property i
  rw [mul_one_div,mul_one_div] at e
  simp only [booked_eq,weight,orbit,reserved_len,denominator_reserved]
  rw [div_lt_div_iff₀ (denominator_pos _) (mul_pos (by positivity) (denominator_pos _)),← mul_assoc]
  exact mul_lt_mul_of_pos_right e (denominator_pos _)

lemma Low.free_nonneg (h : Low m a b) (z : I → ℕ) : 0 ≤ free a b z := by
  rw [free,sub_nonneg]
  by_cases u : z ∈ range reserved
  · obtain ⟨y,rfl⟩ := u
    rw [large,ite_eq_left (reserved_large y)]
    exact (h.booked_lt y).le
  rw [booked_zero _ u]
  exact large_nonneg h.pos.le _ _

end CircleRows
end Tori
end EquivariantThinning
