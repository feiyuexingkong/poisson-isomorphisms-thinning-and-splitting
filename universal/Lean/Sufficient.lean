module

public import OutputRadius

@[expose] public section

/-! # A pointwise sufficient radius and transfer of every tested bound -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {F : Process d → Process d} {W : Process d → ℝ≥0∞}
    {R : ℝ} {S : Set (Process d)}

def Sufficient (F : Process d → Process d) (W : Process d → ℝ≥0∞) :=
  ∀ x y R, W x ≤ ENNReal.ofReal R → cut (ball 0 R) y = cut (ball 0 R) x →
    cut (ball 0 1) (F y) = cut (ball 0 1) (F x)

variable (Q : Poisson volume b ν) (m : Measurable F)
open scoped Classical
local instance (d : ℕ) : Nonempty (IIDCloud.Cloud (Space d)) := ⟨∅⟩

omit [NeZero d] in
theorem sufficient : Sufficient (complete Q m) (radius Q F) := by
  have := Q.prob
  intro x y R h e
  unfold radius at h
  split at h
  · next a =>
    let n := Nat.find (decisive Q F x)
    have b : passes Q F x n := (Nat.find_spec (decisive Q F x)).resolve_right (fun t => t a)
    have hn : (n:ℝ) < R := by
      have l : ENNReal.ofReal ((n:ℝ)+1) ≤ ENNReal.ofReal R := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_one,
          ENNReal.ofReal_natCast]
        exact h
      by_contra! bad
      exact (not_lt_of_ge l) (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith))
    have s : closedBall (0 : Space d) n ⊆ ball 0 R := closedBall_subset_ball hn
    have u : window 0 n y = window 0 n x :=
      (cut_cut s y).symm.trans ((congrArg (cut (closedBall 0 (n:ℝ))) e).trans (cut_cut s x))
    have q : ball (0 : Space d) 1 ⊆ closedBall 0 ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      exact ball_subset_closedBall
    have v : window 0 1 (complete Q m y) = window 0 1 (complete Q m x) :=
      assemble_eq fun j hj => (Q.windows 0).on_window (shell_read m j) (b j hj) y u
    exact (cut_cut q _).symm.trans ((congrArg (cut (ball 0 1)) v).trans (cut_cut q _))
  exact (not_le_of_gt ENNReal.ofReal_lt_top h).elim

omit [NeZero d] in
theorem passing (P : Poisson volume r μ) (hb : 0 < b) (s : ∀ᵐ x ∂ν, x ∈ S) :
    ∀ᵐ x ∂μ, ∀ n, localOn S F x n 1 → radius Q F x ≤ n+1 := by
  have := Q.prob
  have a : ∀ᵐ z ∂μ.prod ν, ∀ n, (Q.windows 0).splice n z ∈ S :=
    ae_all_iff.mpr fun n => ((Q.windows 0).splice_ac (P.local_ac Q hb 0) n).ae s
  filter_upwards [Measure.ae_ae_of_ae_prod a] with x hx n h
  refine radius_le Q (fun j hj => ⟨separate 0 (F x) j,?_⟩)
  exact hx.mono fun z hz => shell_eq hj (h _ (hz n) ((Q.windows 0).agree n n le_rfl x z))

end UniversalPoisson.Local
