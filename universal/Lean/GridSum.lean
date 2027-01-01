module

public import PointLower

@[expose] public section

/-! # Adding the disjoint costs of all pairs of trials -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

structure Separated {I : Type*} (p : I → Space d) (R : ℝ) : Prop where
  zones : ∀ i, outer R (p i)
  pair : ∀ i j, i ≠ j → 100 ≤ dist (p i) (p j)

variable [NeZero d]

theorem grid_sum (P : Poisson volume r μ) (hr : 0 < r) {m : ℕ}
    {p q : Fin (m^d) → Space d} (a : Separated p R) (b : Separated q R)
    (crossing : ∀ i j, 100 ≤ dist (p i) (q j))
    (l : 100 ≤ R) (low : (13*R)^d * rate d k ≤ 1/2) :
    ((m:ℝ)^d)^2 * ((rate d (k+1))^3/2 * μ.real (hit 0)^3) ≤
      (law μ).real (threat d R) := by
  have := law_prob P
  let J := Fin (m^d) × Fin (m^d)
  let A (j : J) := pointCase R (p j.1) (q j.2) k
  have z (j : J) : Zones R (p j.1) (q j.2) :=
    ⟨l,a.zones _,b.zones _,crossing _ _⟩
  have h : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    have w : 100 ≤ dist (q i.2) (p j.1) := by rw [dist_comm]; exact crossing _ _
    refine different_trials (z i) (crossing i.1 j.2) w ?_
    by_cases v : i.1 = j.1
    · exact Or.inr (b.pair _ _ (fun e => ne (Prod.ext v e)))
    exact Or.inl (a.pair _ _ v)
  refine le_trans (b := (law μ).real (⋃ j, A j)) ?_ ?_
  · rw [measureReal_iUnion_fintype (f := A) h (fun j => pointCase_meas _ _ _ _)
      (fun _ => measure_ne_top _ _)]
    have b := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point_lower P hr (z j) low)
    simpa only [J,A,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,sq] using b
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular P hr] with w u e
  obtain ⟨j,jh⟩ := mem_iUnion.mp e
  exact causes u (z j) jh

end UniversalPoisson.Levels
