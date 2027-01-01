module

public import EquivariantSite

@[expose] public section

/-! # Exact avoidance on any finite packing of independent local tests -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

def emptyTests (p : ℕ → Space d) (n : ℕ) : Set (Process d) :=
  {x | ∀ i < n, x ∉ hit (p i)}

theorem empty_next (p : ℕ → Space d) (n : ℕ) :
    emptyTests p (n+1) = emptyTests p n ∩ (hit (p n))ᶜ := by
  ext x
  exact ⟨fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩,fun h i hi =>
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h.1 i) (fun e => e.symm ▸ h.2)⟩

theorem empty_zero (p : ℕ → Space d) : emptyTests p 0 = univ := by
  ext
  simp [emptyTests]

theorem empty_meas (p : ℕ → Space d) (n : ℕ) : MeasurableSet (emptyTests p n) := by
  induction n with
  | zero => rw [empty_zero]; exact MeasurableSet.univ
  | succ n ih => rw [empty_next]; exact ih.inter (hit_meas _).compl

theorem enlarged {o : Space d} {A : Set (Space d)} (h : testBall o ⊆ A) (x : Process d) :
    cut A x ∈ hit o ↔ x ∈ hit o := by
  have t (z : Process d) : cut (testBall o) z ∈ hit o ↔ z ∈ hit o :=
    Set.ext_iff.mp (hit_depends o) z
  rw [← t (cut A x),cut_cut h,t]

def missRate (μ : Measure (Process d)) := μ (hit 0)ᶜ

theorem rate_eq (P : Poisson volume r μ) (o : Space d) :
    μ (hit o)ᶜ = missRate μ := by
  have := P.prob
  rw [missRate,measure_compl (hit_meas o) (measure_ne_top _ _),
    measure_compl (hit_meas 0) (measure_ne_top _ _),hit_stationary P o]

theorem rate_lt (P : Poisson volume r μ) (hr : 0 < r) : missRate μ < 1 := by
  have := P.prob
  rw [missRate,measure_compl (hit_meas _) (measure_ne_top _ _),measure_univ]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hit_positive P hr _).ne'

theorem packing (P : Poisson volume r μ) {p : ℕ → Space d}
    (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j)) (n : ℕ) :
    μ (emptyTests p n) = missRate μ ^ n := by
  have := P.prob
  induction n with
  | zero => rw [empty_zero,measure_univ,pow_zero]
  | succ n ih =>
    let A := ⋃ i < n, testBall (p i)
    have ma : MeasurableSet A := MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_ball
    have ad : Disjoint A (testBall (p n)) := by
      apply disjoint_left.mpr
      intro v h b
      obtain ⟨i,hi,a⟩ := mem_iUnion₂.mp h
      linarith [mem_ball.mp a,mem_ball.mp b,dist_triangle (p i) v (p n),
        dist_comm (p i) v,sep i n hi]
    have e : cut A ⁻¹' emptyTests p n = emptyTests p n := by
      ext x
      have u (i : ℕ) (hi : i < n) : cut A x ∈ hit (p i) ↔ x ∈ hit (p i) :=
        enlarged (subset_iUnion₂ (s := fun i _ => testBall (p i)) i hi) x
      exact ⟨fun h i hi b => h i hi ((u i hi).mpr b),fun h i hi b => h i hi ((u i hi).mp b)⟩
    have a := (P.indep (B := testBall (p n)) ma measurableSet_ball ad).measure_inter_preimage_eq_mul
      _ _ (empty_meas p n) (hit_meas (p n)).compl
    rw [e,preimage_compl,hit_depends,ih,rate_eq P] at a
    rw [empty_next,pow_succ,a]

end UniversalPoisson.Clusters
