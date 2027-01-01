module

public import HazardExponential
public import SegmentSplit

@[expose] public section

/-! # Successive arrivals on the right half-line and their probability generating functional -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


def running (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x i

/-- The zeroth arrival is the first waiting time, strictly after time zero. -/
def arrival (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), x i

def product (g : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∏ i ∈ Finset.range n, g (arrival x i)

/-- For factors between zero and one this is the limit of the finite products. -/
def pg (g : ℝ → ℝ) (x : ℕ → ℝ) := ⨅ n : ℕ, product g x n

@[fun_prop] lemma running_meas (n : ℕ) : Measurable (fun x => running x n) := by
  unfold running
  fun_prop

@[fun_prop] lemma arrival_meas (n : ℕ) : Measurable (fun x => arrival x n) :=
  running_meas (n+1)

variable {g : ℝ → ℝ}

@[fun_prop] lemma product_meas (mg : Measurable g) (n : ℕ) :
    Measurable (fun x => product g x n) := by
  unfold product
  fun_prop

@[fun_prop] lemma pg_meas (mg : Measurable g) : Measurable (pg g) :=
  Measurable.iInf fun i => product_meas mg i

lemma product_nonneg (hg : ∀ t, g t ∈ Icc 0 1) (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ product g x n := Finset.prod_nonneg fun _ _ => (hg _).1

lemma product_anti (hg : ∀ t, g t ∈ Icc 0 1) (x : ℕ → ℝ) : Antitone (product g x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [product,Finset.prod_range_succ]
  exact mul_le_of_le_one_right (product_nonneg hg x n) (hg _).2

lemma product_le (hg : ∀ t, g t ∈ Icc 0 1) (x : ℕ → ℝ) (n : ℕ) : product g x n ≤ 1 :=
  (product_anti hg x (Nat.zero_le n)).trans_eq (by simp [product])

lemma product_limit (hg : ∀ t, g t ∈ Icc 0 1) (x : ℕ → ℝ) :
    Tendsto (product g x) atTop (𝓝 (pg g x)) :=
  tendsto_atTop_ciInf (product_anti hg x) ⟨0,by rintro _ ⟨i,rfl⟩; exact product_nonneg hg x i⟩

lemma pg_bounds (hg : ∀ t, g t ∈ Icc 0 1) (x : ℕ → ℝ) : pg g x ∈ Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (product_limit hg x)
    (Eventually.of_forall fun n => ⟨product_nonneg hg x n,product_le hg x n⟩)

end RenewalSymmetry.Poisson
