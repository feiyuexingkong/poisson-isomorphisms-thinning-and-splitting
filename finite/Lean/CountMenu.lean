module

public import Response

@[expose] public section

/-!
# The randomized menu on a fixed count stratum

Each cell receives its intended count mass. Its weights on the permutations
add to a constant at each input. Both endpoints use constant weights.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

abbrev History {S : Type*} [MeasurableSpace S] (ν : Measure S) (G : Set (S ≃ᵐ S)) :=
  ∀ i, Correction ν G i

variable {S : Type*} [MeasurableSpace S] {n : ℕ} {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {P Q : ℕ → ℝ} {t : Table} {L R : Side n}

def num (n : ℕ) : ℝ := Fintype.card (Perm n)
lemma num_pos (n : ℕ) : 0 < num n := by unfold num; positivity

def price (P : ℕ → ℝ) (t : Table) (L R : Side n) (k : Slot n) :=
  t (L.size k) (R.size k) / (num n * P n)

def lottery (A B : History ν G) (P : ℕ → ℝ) (t : Table) (L R : Side n)
    (k : Slot n) (x : Tuple S n) :=
  price P t L R k * density (A (L.size k)) (B (R.size k)) (L.port k) (R.port k) x

variable (A B : History ν G)

lemma lottery_flip (P : ℕ → ℝ) (t : Table) (L R : Side n) :
    lottery B A P (fun i j => t j i) R L = lottery A B P t L R := by
  funext k x
  rw [lottery,lottery,density_comm]
  rfl

lemma lottery_total (M : Margin P Q t) (H : Partners L R) (x : Tuple S n) :
    ∑ k, ∑ π : Perm n, lottery A B P t L R k (perm π x) = 1 := by
  have hp := M.input n
  have hc := num_pos n
  simp only [lottery, ← Finset.mul_sum, density_sum, price,← Finset.sum_mul,
    ← Finset.sum_div, H.fold, M.diagonal]
  change P n / (num n * P n) * num n = 1
  field_simp

def menu (M : Margin P Q t) (H : Partners L R) : Weights G n (Slot n) where
  p := lottery A B P t L R
  meas _ := measurable_const.mul (density_meas _ _ _ _)
  stable _ g hg x := congrArg (fun a => _ * a) (density_stable _ _ _ _ g hg x)
  nonneg _ x := mul_nonneg
    (div_nonneg (M.nonneg _ _) (mul_pos (num_pos n) (M.input n)).le)
    (density_nonneg _ _ _ _ x)
  total := lottery_total A B M H

structure Follows (D : Decision ν G n (Slot n)) (A B : History ν G)
    (P : ℕ → ℝ) (t : Table) (L R : Side n) : Prop where
  law : ∀ k π, ∀ f ∈ Tests (Fin n) S,
    (∫ x, hit (D.D k π) x * f x ∂iid ν n) =
      ∫ x, lottery A B P t L R k (perm π x) * f x ∂iid ν n

variable {A B} {D : Decision ν G n (Slot n)}

lemma Follows.flip (h : Follows D A B P t L R) :
    Follows D B A P (fun i j => t j i) R L := by
  constructor
  rw [lottery_flip]
  exact h.law

lemma create_decision [IsProbabilityMeasure ν] [NeZero n] (C : OrderCode ν G n)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (M : Margin P Q t) (H : Partners L R)
    (A B : History ν G) : ∃ D : Decision ν G n (Slot n), Follows D A B P t L R := by
  obtain ⟨D,law⟩ := orbit_purification C (menu A B M H) hG
  exact ⟨D,⟨law⟩⟩

namespace Decision

variable (D : Decision ν G n (Slot n))

def event (k : Slot n) : Set (Tuple S n) := {x | ∃ π, x ∈ D.D k π}

lemma event_meas (k : Slot n) : MeasurableSet (D.event k) := by
  simp only [event,ofPred_exists]
  exact MeasurableSet.iUnion (D.meas k)

lemma event_stable (k : Slot n) : Stable G (D.event k) := by
  intro g hg x
  simp only [event,mem_ofPred_eq,D.stable _ _ g hg]

lemma event_labels (k : Slot n) (σ : Perm n) (x : Tuple S n) :
    perm σ x ∈ D.event k ↔ x ∈ D.event k := by
  constructor
  · rintro ⟨π,hπ⟩
    exact ⟨σ * π,(D.relabel _ _ _ _).mp hπ⟩
  · rintro ⟨π,hπ⟩
    exact ⟨σ⁻¹ * π,(D.relabel _ _ _ _).mpr (by simpa using hπ)⟩

lemma event_sum (k : Slot n) (x : Tuple S n) :
    hit (D.event k) x = ∑ π, hit (D.D k π) x := by
  by_cases h : x ∈ D.event k
  · obtain ⟨π,hπ⟩ := h
    have h : x ∈ D.event k := ⟨π,hπ⟩
    rw [Finset.sum_eq_single π]
    · simp only [hit,indicator_of_mem h,indicator_of_mem hπ]
    · intro σ _ hs
      exact indicator_of_notMem (fun hx => hs (D.unique x _ _ _ _ hx hπ).2) _
    · simp
  rw [hit,indicator_of_notMem h]
  exact (Finset.sum_eq_zero fun π _ => indicator_of_notMem (fun hx => h ⟨π,hx⟩) _).symm

end Decision

def Side.all (L : Side n) := L.size.symm (Fin.last n)

lemma Side.all_size (L : Side n) : (L.size L.all).val = n := by
  simp [Side.all]

lemma Partners.all_zero (H : Partners L R) : (R.size L.all).val = 0 := by
  rw [H.remaining,L.all_size,Nat.sub_self]

lemma Partners.eq_all (H : Partners L R) {k : Slot n} (h : (R.size k).val = 0) :
    k = L.all := by
  apply L.size.injective
  apply Fin.ext
  rw [L.all_size]
  simpa only [h,add_zero] using H.total k

variable [IsProbabilityMeasure ν]

lemma Follows.endpoint_law (h : Follows D A B P t L R) (M : Margin P Q t)
    (H : Partners L R) (f : Tuple S n → ℝ) (hf : f ∈ Tests (Fin n) S) :
    P n * (∫ x, hit (D.event L.all) x * f x ∂iid ν n) =
      t n 0 * ∫ x, f x ∂iid ν n := by
  have one (π : Perm n) :
      (∫ x, hit (D.D L.all π) x * f x ∂iid ν n) =
        t n 0 / (num n * P n) * ∫ x, f x ∂iid ν n := by
    rw [h.law L.all π f hf]
    simp only [lottery,density_end _ _ _ _ (Or.inr H.all_zero),mul_one,price,
      H.all_zero,L.all_size,integral_const_mul]
  have it (π : Perm n) (_ : π ∈ Finset.univ) :
      Integrable (fun x => hit (D.D L.all π) x * f x) (iid ν n) :=
    integral_bdd_mul (hit_meas (D.meas _ _)) (hit_norm _) hf.1 hf.2.1
  simp_rw [D.event_sum,Finset.sum_mul]
  rw [integral_finsetSum _ it]
  simp_rw [one]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp := M.input n
  have hc := num_pos n
  unfold num at *
  field_simp

def Follows.endpoint (h : Follows D A B P t L R) (M : Margin P Q t) (H : Partners L R) :
    Endpoint ν G n (P n) (t n 0) :=
  ⟨D.event L.all,D.event_meas _,D.event_stable _,h.endpoint_law M H⟩

end PoissonGroups
