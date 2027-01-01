module

public import Flux
public import FarGap

@[expose] public section

/-! # Quantile matching of two discrete tails -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def overlap (x x' y y' : ℝ) := max (min x y - max x' y') 0
def sectionMass (x x' z : ℝ) := max (min x z - x') 0

variable {x x' y y' : ℝ}

lemma overlap_nonneg (x x' y y' : ℝ) : 0 ≤ overlap x x' y y' := le_max_right ..

lemma overlap_swap (x x' y y' : ℝ) : overlap x x' y y' = overlap y y' x x' := by
  rw [overlap,overlap,min_comm,max_comm x' y']

lemma overlap_zero (h : y ≤ x') : overlap x x' y y' = 0 :=
  max_eq_right (sub_nonpos.mpr ((min_le_right ..).trans (h.trans (le_max_left ..))))

lemma overlap_full (h : x ≤ y) (k : x' ≤ y') :
    overlap x x' y y' = max (x-y') 0 := by
  rw [overlap,min_eq_left h,max_eq_right k]

lemma overlap_diff (h : y' ≤ y) :
    overlap x x' y y' = sectionMass x x' y - sectionMass x x' y' := by
  unfold overlap sectionMass
  rcases le_total y' x' with w|w
  · rw [max_eq_left w,max_eq_right (sub_nonpos.mpr ((min_le_right x y').trans w)),sub_zero]
  rw [max_eq_right w]
  rcases le_total y' x with k|k
  · rw [max_eq_left (sub_nonneg.mpr (le_min k h)),min_eq_right k,
      max_eq_left (sub_nonneg.mpr w),max_eq_left
        (sub_nonneg.mpr (w.trans (le_min k h)))]
    ring
  rw [max_eq_right (sub_nonpos.mpr ((min_le_left ..).trans k)),
    min_eq_left k,min_eq_left (k.trans h),sub_self]

lemma section_top (h : x ≤ y) (k : x' ≤ x) : sectionMass x x' y = x-x' := by
  rw [sectionMass,min_eq_left h,max_eq_left (sub_nonneg.mpr k)]

lemma section_bottom (h : y ≤ x') : sectionMass x x' y = 0 :=
  max_eq_right (sub_nonpos.mpr ((min_le_right ..).trans h))

structure Coupled (A B : ℕ → ℝ) : Prop where
  eq : A 0 = B 0
  left : Antitone A
  right : Antitone B
  pos : ∀ i, 0 ≤ A i
  decay : Tendsto B atTop (𝓝 0)
  shift : ∀ i, A i ≤ B (i+1)

def join (A B : ℕ → ℝ) : Table :=
  fun i j => overlap (A i) (A (i+1)) (B (i+j)) (B (i+j+1))

namespace Coupled
variable {A B : ℕ → ℝ} (c : Coupled A B)
include c

lemma singleton (i : ℕ) : join A B i 1 = max (A i - B (i+2)) 0 :=
  overlap_full (c.shift i) (c.shift (i+1))

lemma no_zero (i : ℕ) : join A B i 0 = 0 := by
  rw [join,overlap_swap,overlap_zero (c.shift i)]

lemma pref (i n : ℕ) :
    (∑ j ∈ Finset.range n, join A B i j) =
      A i - A (i+1) - sectionMass (A i) (A (i+1)) (B (i+n)) := by
  have h := Finset.sum_range_sub' (fun j => sectionMass (A i) (A (i+1)) (B (i+j))) n
  have e : sectionMass (A i) (A (i+1)) (B (i+0)) = A i - A (i+1) :=
    section_top ((c.shift i).trans (c.right (Nat.le_succ _))) (c.left (Nat.le_succ _))
  rw [e] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  exact overlap_diff (c.right (Nat.le_succ (i+j)))

lemma row (i : ℕ) : HasSum (join A B i) (A i-A (i+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => overlap_nonneg ..) _).mpr
  have h : Tendsto (fun n => B (i+n)) atTop (𝓝 0) :=
    c.decay.comp (tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left n i) tendsto_id)
  have e : Continuous (sectionMass (A i) (A (i+1))) := by unfold sectionMass; fun_prop
  have g := e.continuousAt.tendsto.comp h
  rw [section_bottom (c.pos (i+1))] at g
  change Tendsto (fun n => ∑ j ∈ Finset.range n, join A B i j) atTop _
  simp only [c.pref]
  simpa only [Function.comp_def,sub_zero] using tendsto_const_nhds (x := A i-A (i+1)) |>.sub g

lemma diagonal (n : ℕ) : diag (join A B) n = B n-B (n+1) := by
  let f i := sectionMass (B n) (B (n+1)) (A i)
  have h : diag (join A B) n = ∑ i ∈ Finset.range (n+1), (f i-f (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [join,Nat.add_sub_of_le t,overlap_swap,overlap_diff (c.left (Nat.le_succ _))]
  have e : f 0 = B n-B (n+1) := section_top
    ((c.right (Nat.zero_le n)).trans_eq c.eq.symm) (c.right (Nat.le_succ n))
  have u : f (n+1) = 0 := section_bottom ((c.shift _).trans (c.right (Nat.le_succ _)))
  rw [h,Finset.sum_range_sub',e,u,sub_zero]

end Coupled

end Closing
end FinitePoissonSplitting
