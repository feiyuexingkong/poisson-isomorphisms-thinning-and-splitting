module

public import LowWeights

@[expose] public section

/-! # Signed corrections to a constant interior layer -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t : ℝ}
  {n : ℕ} {U : Set (Cloud S)}

structure Shift (S : Type*) [MeasurableSpace S] (T : Plan a b L) (n : ℕ) where
  adj : Slot n → Tuple S n → ℝ
  meas : ∀ k, Measurable (adj k)
  balance : ∀ z, ∑ π : Perm n, ∑ k, adj k (perm π z) = 0
  pos : ∀ k z, 0 ≤ slice (total a b T.z) n k + adj k z

namespace Shift

variable {T : Plan a b L} (Z : Shift S T n)

def batch (s : Band a b t) : Batch S n (P a b n) where
  w k z := slice (total a b T.z) n k + Z.adj k z
  meas k := measurable_const.add (Z.meas k)
  nonneg := Z.pos
  total z := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib,(s.mass T n).total,Z.balance,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero,num]
  pos := (s.mass T n).pos

variable [IsProbabilityMeasure ν] [MeasurableEq S]

lemma adjusted {s : Band a b t} {D : Decision ν ∅ n (Slot n)}
    (r : Implements (Z.batch s) D) {J K : Side n} (H : Partners J K)
    (hn : 0 < n) (zero : slice (total a b T.z) n J.all = 0)
    (endpt : ∀ z, Z.adj J.all z = 0)
    (hu : MeasurableSet U) (k : Slot n) {v : ℝ}
    (m : Moment (iid ν n) (fun z => score U (z ∘ J.port k)) (Z.adj k) v) :
    P a b n*D.cell J U k = slice (total a b T.z) n k * base ν U (J.size k) + v := by
  by_cases h : k = J.all
  · subst k
    have e : ∀ z, (Z.batch s).w J.all z = 0 := fun z => by
      change slice (total a b T.z) n J.all + Z.adj J.all z = 0
      rw [zero,endpt,add_zero]
    have q := m.value
    simp only [endpt,zero_mul,integral_zero] at q
    rw [r.zero_cell J hu hn e,zero,zero_mul,← q,add_zero,mul_zero]
  rw [r.proper_cell H hu k (Nat.pos_of_ne_zero (fun v => h (H.eq_all v)))]
  exact ((constant_score (J.port k) hu (slice (total a b T.z) n k)).plus m).value

lemma overall [NullSingletonClass ν] {s : Band a b t} {D : Decision ν ∅ n (Slot n)}
    (r : Implements (Z.batch s) D) {J K : Side n} (H : Partners J K)
    (hn : 0 < n) (zero : slice (total a b T.z) n J.all = 0)
    (endpt : ∀ z, Z.adj J.all z = 0)
    (d : LabelRule S n) (hu : MeasurableSet U) (v : Slot n → ℝ)
    (m : ∀ k, Moment (iid ν n) (fun z => score U (z ∘ J.port k)) (Z.adj k) (v k)) :
    outcome ν (P a b n) (D.respond J d) U - target ν (slice (total a b T.z) n) J U =
      ∑ k, v k := by
  rw [outcome,D.response_integral J U d hu,Finset.mul_sum]
  have eq := fun k => Z.adjusted r H hn zero endpt hu k (m k)
  simp only [eq,Finset.sum_add_distrib,target,add_sub_cancel_left]

end Shift

lemma zero_moment {f : Tuple S n → ℝ} (ν : Measure S) :
    Moment (iid ν n) f (fun _ => 0) 0 := by
  constructor <;> simp

end Minimum
end FinitePoissonSplitting
