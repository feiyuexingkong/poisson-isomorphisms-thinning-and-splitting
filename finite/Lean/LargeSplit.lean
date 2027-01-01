module

public import CompactSplit
public import PlainCode
public import Process

@[expose] public section

/-!
# Splitting at all sufficiently large rates on fixed rays

Specialize the finite-block construction to an empty family of required
symmetries. The Borel injection of an entire tuple supplies all codes.
This proves existence on every diffuse standard Borel probability space.
-/
open MeasureTheory Set Filter Real IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {a b θ : ℝ} {m : ℕ} {G : Set (S ≃ᵐ S)} {F H : Cloud S → Cloud S}

theorem partitions_of_block (h : BlockSplit ν G a b m F H) : Partitions F H where
  left := h.left.meas
  right := h.right.meas
  disjoint x := Finset.disjoint_left.mpr fun y hy => (h.part x y).2 hy
  cover x y := (h.part x y).1

theorem admits_of_block (ha : 0 < a) (hb : 0 < b) (h : BlockSplit ν G a b m F H) :
    Admits ν a b := ⟨ha,hb,F,H,partitions_of_block h,h.lawA,h.lawB⟩

variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] [StandardBorelSpace S]

theorem plan_admits (ha : 0 < a) (hb : 0 < b) (hm : 2 ≤ m) (T : CountPlan a b m) :
    Admits ν a b := by
  obtain ⟨F,H,w⟩ := compact_split ν (G := ∅) (by simp) (fun n _ => ⟨plainCode ν n⟩)
    hm ha hb T
  exact admits_of_block ha hb w

theorem diffuse_large (ha : 0 < a) (o : b ≤ a) (lb : 3 * √a ≤ b) :
    Admits ν a b :=
  plan_admits ν ha (scale_of_large ha o lb).dpos le_rfl (largePlan ha o lb)

/-- Theorem 3.1. Both outputs consist of original points, with exactly the
prescribed laws on all measurable sets of unordered configurations. -/
theorem large_split (ha : 0 < a) (o : b ≤ a) (lb : 3 * √a ≤ b) : Feasible a b :=
  diffuse_large uniformInterval ha o lb

/-- A version spelling out the deterministic functions and the two laws. -/
theorem large_split_maps (ha : 0 < a) (o : b ≤ a) (lb : 3 * √a ≤ b) :
    ∃ A B : Cloud unitInterval → Cloud unitInterval, Partitions A B ∧
      (process uniformInterval (a+b)).map A = process uniformInterval a ∧
      (process uniformInterval (a+b)).map B = process uniformInterval b :=
  (large_split ha o lb).2.2

theorem large_split_ray (p : 0 < θ) (u : θ ≤ 1) (h : 9 / θ^2 ≤ a) :
    Feasible a (θ*a) := by
  have pa := (show 0 < 9 / θ^2 by positivity).trans_le h
  exact large_split pa (mul_le_of_le_one_left pa.le u) (scale_on_ray p h)

theorem every_fixed_ratio (p : 0 < θ) (u : θ ≤ 1) :
    ∀ᶠ a : ℝ in atTop, Feasible a (θ*a) :=
  (eventually_ge_atTop (9/θ^2)).mono fun _ h => large_split_ray p u h

theorem diagonal_large (h : 9 ≤ a) : Feasible a a := by
  simpa only [one_mul] using large_split_ray (a := a) zero_lt_one le_rfl
    (by simpa using h)

theorem every_large_total (h : 18 ≤ a) :
    ∃ u v : ℝ, u+v = a ∧ Feasible u v :=
  ⟨a/2,a/2,by ring,diagonal_large (by linarith)⟩

end FinitePoissonSplitting
