module

public import FirstWindow
public import RigidMotion

@[expose] public section

/-!
# A common Borel version with finite determination for every completion

The reference process is used to fill the exterior only in the
verification. The map itself is defined on every configuration and
does not depend on the source rate. Each available certificate gives
the same window bound before and after extension.
-/
open Set Function Metric MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace UniversalPoisson.Config

variable {d : ℕ} {r b : ℝ≥0} {μ ν : Measure (Process d)}
    {F : Process d → Process d}

def localOn (S : Set (Process d)) (F : Process d → Process d) (x : Process d)
    (n k : ℕ) : Prop :=
  ∀ y ∈ S, window 0 n y = window 0 n x → window 0 k (F y) = window 0 k (F x)

theorem shell_eq {x y : Process d} {j k : ℕ} (jk : j ≤ k)
    (e : window 0 k x = window 0 k y) : separate 0 x j = separate 0 y j := by
  have h : shell (0 : Space d) j ⊆ closedBall 0 (k:ℝ) := by
    intro z hz
    exact mem_closedBall.mpr ((Nat.le_ceil (dist z 0)).trans
      (Nat.cast_le.mpr (le_trans (le_of_eq hz) jk)))
  have a : cut (shell 0 j) x = cut (shell 0 j) y := by
    rw [← cut_cut h x,← cut_cut h y]
    exact congrArg (cut _) e
  have b := congrArg Config.pts a
  apply IIDCloud.Cloud.ext
  apply Finset.ext
  intro z
  rw [separate,separate,mem_cloud,mem_cloud]
  exact Set.ext_iff.mp b z

theorem assemble_eq {f g : ℕ → IIDCloud.Cloud (Space d)} {k : ℕ}
    (e : ∀ j ≤ k, f j = g j) :
    window 0 k (assemble 0 f) = window 0 k (assemble 0 g) := by
  ext z
  change (z ∈ (f ⌈dist z 0⌉₊).pts ∧ z ∈ closedBall (0 : Space d) (k:ℝ)) ↔
    (z ∈ (g ⌈dist z 0⌉₊).pts ∧ z ∈ closedBall (0 : Space d) (k:ℝ))
  exact and_congr_left fun hz => by rw [e _ (Nat.ceil_le.mpr (mem_closedBall.mp hz))]

local instance (d : ℕ) : Nonempty (IIDCloud.Cloud (Space d)) := ⟨∅⟩

variable (Q : Poisson volume b ν) (m : Measurable F)

include m in
theorem shell_read (k : ℕ) : Measurable (fun x => separate 0 (F x) k) :=
  (measurable_pi_apply k).comp ((measurable_separate 0).comp m)

def complete (Q : Poisson volume b ν) (m : Measurable F) (x : Process d) : Process d :=
  have := Q.prob
  assemble 0 fun k => (Q.windows 0).extend (shell_read m k) x

theorem complete_meas : Measurable (complete Q m) := by
  have := Q.prob
  exact (measurable_assemble 0).comp (Measurable.of_eval fun k =>
    (Q.windows 0).extension_meas (shell_read m k))

theorem completion (P : Poisson volume r μ) (hb : 0 < b)
    {S : Set (Process d)} (s : ∀ᵐ y ∂ν, y ∈ S) :
    ∀ᵐ x ∂μ, ∀ n k, localOn S F x n k → ∀ y, window 0 n y = window 0 n x →
      window 0 k (complete Q m y) = window 0 k (F x) := by
  have := Q.prob
  have a (j : ℕ) := (Q.windows 0).complete_on (shell_read m j) (P.local_ac Q hb 0) s
  filter_upwards [ae_all_iff.mpr a] with x hx n k f y e
  conv_rhs => rw [← assemble_separate 0 (F x)]
  apply assemble_eq
  intro j hj
  obtain ⟨u,v⟩ := hx j n (fun z hz he => shell_eq hj (f z hz he))
  exact (v y e).trans u

theorem complete_finitary (P : Poisson volume r μ) (hb : 0 < b)
    {S : Set (Process d)} (s : ∀ᵐ y ∂ν, y ∈ S)
    (l : ∀ᵐ x ∂μ, ∀ k, ∃ n, localOn S F x n k) :
    complete Q m =ᵐ[μ] F ∧ Finitary (window 0) (window 0) μ (complete Q m) := by
  apply eventually_and.mp
  filter_upwards [completion Q m P hb s,l] with x hx a
  constructor
  · apply window_sep 0
    intro k
    obtain ⟨n,h⟩ := a k
    exact hx n k h x rfl
  intro k
  obtain ⟨n,h⟩ := a k
  exact ⟨n,fun y e => (hx n k h y e).trans (hx n k h x rfl).symm⟩

end UniversalPoisson.Config
