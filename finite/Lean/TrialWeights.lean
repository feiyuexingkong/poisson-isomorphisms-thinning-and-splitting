module

public import TrialPorts
public import TrialLaw

@[expose] public section

/-!
# A pair of trials sharing a layer of proper outputs

Each trial keeps its own target cell on success. Failures and unused
mass are distributed in proportion to the residual count table.
-/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}
  {L R : Side n} {t : Slot n → ℝ}

structure Attempt (ν : Measure S) {n : ℕ} (L R : Side n) where
  m : ℕ
  r : ℝ
  candidate : Candidate S L R m
  mask : Mask ν m r
  price : ℝ
  nonneg : 0 ≤ price
  pos : 0 < r
  lt : r < 1

namespace Attempt
variable (A : Attempt ν L R)

def take (k : Slot n) : ℝ := if k = A.candidate.idx then A.price else 0

def paid (k : Slot n) := A.take k * (1-A.r)
def cost := A.price * (1-A.r)
def success (k : Slot n) (x : Tuple S n) :=
  A.take k * (1-A.mask.view A.candidate.e x)
def failure (x : Tuple S n) :=
  A.price * A.mask.view (A.candidate.e.trans A.candidate.σ.toEmbedding) x
def own (x : Tuple S n) := A.price * A.mask.view A.candidate.e x

lemma take_nonneg (k : Slot n) : 0 ≤ A.take k := by
  unfold take
  split
  · exact A.nonneg
  · exact le_rfl

lemma paid_nonneg (k : Slot n) : 0 ≤ A.paid k :=
  mul_nonneg (A.take_nonneg k) (sub_nonneg.mpr A.lt.le)

lemma take_sum : ∑ k, A.take k = A.price := by simp [take]

lemma paid_sum : ∑ k, A.paid k = A.cost := by
  simp only [paid,← Finset.sum_mul,A.take_sum,cost]

lemma success_sum (x : Tuple S n) : ∑ k, A.success k x = A.price - A.own x := by
  simp only [success,← Finset.sum_mul,A.take_sum,own]
  ring

lemma failure_sum (x : Tuple S n) :
    ∑ π : Perm n, (A.failure (perm π x) - A.own (perm π x)) = 0 := by
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulRight A.candidate.σ)
    (fun π : Perm n => A.own (perm π x))

lemma success_nonneg (k : Slot n) (x : Tuple S n) : 0 ≤ A.success k x :=
  mul_nonneg (A.take_nonneg _) (sub_nonneg.mpr (A.mask.view_bounds _ _).2)

lemma failure_nonneg (x : Tuple S n) : 0 ≤ A.failure x :=
  mul_nonneg A.nonneg (A.mask.view_bounds _ _).1

lemma success_meas (k : Slot n) : Measurable (A.success k) :=
  measurable_const.mul (measurable_const.sub (A.mask.view_meas _))

lemma failure_meas : Measurable A.failure := measurable_const.mul (A.mask.view_meas _)

end Attempt

variable {A : Attempt ν L R} {B : Attempt ν R L}

structure Admissible (P : ℝ) (t : Slot n → ℝ) (A : Attempt ν L R) (B : Attempt ν R L) : Prop where
  pos : 0 < P
  reserve : ∀ x, 0 ≤ P - (A.price + B.price) + A.failure x + B.failure x
  space : 0 < P - (A.cost + B.cost)
  cell : ∀ k, A.paid k + B.paid k ≤ t k
  total : ∑ k, t k = P

namespace Admissible
variable (h : Admissible P t A B)

theorem swap (h : Admissible P t A B) : Admissible P t B A :=
  ⟨h.pos,fun x => by linarith [h.reserve x],by linarith [h.space],
    fun k => (add_comm _ _).le.trans (h.cell k),h.total⟩

theorem of_prices (pos : 0 < P) (capacity : A.price + B.price ≤ P)
    (cell : ∀ k, A.paid k + B.paid k ≤ t k) (total : ∑ k, t k = P) : Admissible P t A B := by
  refine ⟨pos,fun x => by linarith [A.failure_nonneg x,B.failure_nonneg x],?_,cell,total⟩
  have h₁ := mul_nonneg A.nonneg A.pos.le
  have h₂ := mul_nonneg B.nonneg B.pos.le
  unfold Attempt.cost
  rcases lt_or_eq_of_le capacity with q|q
  · linarith
  rcases lt_or_eq_of_le A.nonneg with p|p
  · linarith [mul_pos p A.pos]
  have r : 0 < B.price := by linarith
  linarith [mul_pos r B.pos]

def portion (P : ℝ) (t : Slot n → ℝ) (A : Attempt ν L R) (B : Attempt ν R L) (k : Slot n) :=
  (t k - (A.paid k + B.paid k)) / (P - (A.cost + B.cost))

include h in
theorem portion_sum : ∑ k, portion P t A B k = 1 := by
  simp only [portion,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    h.total,A.paid_sum,B.paid_sum,div_self h.space.ne']

include h in
theorem portion_nonneg (k : Slot n) : 0 ≤ portion P t A B k :=
  div_nonneg (sub_nonneg.mpr (h.cell _)) h.space.le

def weight (P : ℝ) (t : Slot n → ℝ) (A : Attempt ν L R) (B : Attempt ν R L)
    (k : Slot n) (x : Tuple S n) :=
  A.success k x + B.success k x +
    portion P t A B k * (P - (A.price + B.price) + A.failure x + B.failure x)

theorem weight_swap (k : Slot n) (x : Tuple S n) :
    weight P t A B k x = weight P t B A k x := by
  unfold weight portion
  rw [add_comm B.cost,add_comm (B.paid k),add_comm B.price]
  ring

include h in
theorem weight_total (x : Tuple S n) :
    ∑ k, ∑ π : Perm n, weight P t A B k (perm π x) = num n * P := by
  rw [Finset.sum_comm]
  have e (y : Tuple S n) : ∑ k, weight P t A B k y =
      P + (A.failure y - A.own y) + (B.failure y - B.own y) := by
    simp only [weight, Finset.sum_add_distrib, ← Finset.sum_mul,h.portion_sum,
      A.success_sum,B.success_sum]
    ring
  simp only [e,Finset.sum_add_distrib,A.failure_sum,B.failure_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero,num]

def batch (h : Admissible P t A B) : Batch S n P where
  w := weight P t A B
  meas k := ((A.success_meas k).add (B.success_meas k)).add
    (measurable_const.mul ((measurable_const.add A.failure_meas).add B.failure_meas))
  nonneg k x := add_nonneg (add_nonneg (A.success_nonneg k x) (B.success_nonneg k x))
    (mul_nonneg (h.portion_nonneg _) (h.reserve x))
  total := h.weight_total
  pos := h.pos

include h in
theorem off {k : Slot n} (hz : t k = 0) (x : Tuple S n) : h.batch.w k x = 0 := by
  have p : A.paid k = 0 := by
    linarith [h.cell k,A.paid_nonneg k,B.paid_nonneg k]
  have q : B.paid k = 0 := by
    linarith [h.cell k,A.paid_nonneg k,B.paid_nonneg k]
  have l : A.take k = 0 := (mul_eq_zero.mp p).resolve_right (sub_pos.mpr A.lt).ne'
  have r : B.take k = 0 := (mul_eq_zero.mp q).resolve_right (sub_pos.mpr B.lt).ne'
  change weight P t A B k x = 0
  simp only [weight,Attempt.success,portion,l,r,hz,p,q,zero_mul,add_zero,sub_zero,zero_div]

end Admissible
end Trial
end FinitePoissonSplitting
