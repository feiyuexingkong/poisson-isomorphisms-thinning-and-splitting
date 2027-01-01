module

public import TupleOrbits
public import SeedNest

@[expose] public section

/-!
# A canonical measurable selection from closed sets in a proper space
-/

open Metric Set Function TopologicalSpace
noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] {ι : Type*}

open Filter PoissonGroups.Binary

variable {X : Type*} [MeasurableSpace X] [ProperSpace M] [MeasurableSpace M]
  [BorelSpace M] [Nonempty M]

/-- The construction depends on a parameter only through its fibre.
Thus points with identical fibres receive the very same representative. -/
theorem select_cluster (C : X → Set M)
    (closed : ∀ x, IsClosed (C x)) (ne : ∀ x, (C x).Nonempty)
    (hits : ∀ s, IsCompact s → MeasurableSet {x | ∃ y ∈ C x, y ∈ s}) :
    ∃ f : X → M, Measurable f ∧ (∀ x, f x ∈ C x) ∧
      ∀ x y, C x = C y → f x = f y := by
  classical
  let d := denseSeq M
  let r := fun n : ℕ => (1/2:ℝ)^n
  have pos (n) : 0 < r n := by unfold r; positivity
  let hit (n : ℕ) (x : X) (k : ℕ) := ∃ y ∈ C x, y ∈ closedBall (d k) (r n)
  let step (n : ℕ) (f : X → M) (x : X) (k : ℕ) :=
    hit (n+1) x k ∧ dist (f x) (d k) ≤ 2 * r n
  let q : ℕ → X → M := Nat.rec (fun x => d (seek (hit 0 x)))
    (fun n f x => d (seek (step n f x)))

  have q0 (x) : q 0 x = d (seek (hit 0 x)) := rfl
  have qs (n x) : q (n+1) x = d (seek (step n (q n) x)) := rfl
  have mh (n k) : MeasurableSet {x | hit n x k} :=
    hits _ (isCompact_closedBall _ _)
  have mq (n) : Measurable (q n) := by
    induction n with
    | zero => exact (measurable_of_countable d).comp (seek_meas (p:=hit 0) (mh _))
    | succ n ih =>
      exact (measurable_of_countable d).comp (seek_meas (p:=step n (q n)) (fun k =>
        (mh (n+1) k).inter (measurableSet_le (ih.dist measurable_const) measurable_const)))
  have eq (x y) (e : C x = C y) (n : ℕ) : q n x = q n y := by
    have hh (j) : hit j x = hit j y := by unfold hit; rw [e]
    induction n with
    | zero => rw [q0,q0 y,hh]
    | succ n ih =>
      have hh' : step n (q n) x = step n (q n) y := by unfold step; rw [ih,hh]
      rw [qs,qs n y,hh']
  have go (x : X) (n : ℕ) (ex : ∃ y ∈ C x, dist y (q n x) ≤ r n) :
      step n (q n) x (seek (step n (q n) x)) := by
    obtain ⟨y,hy,hd⟩ := ex
    obtain ⟨k,hk⟩ := (denseRange_denseSeq M).exists_dist_lt y (pos (n+1))
    change dist y (d k) < r (n+1) at hk
    have he : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
    exact request ⟨k,⟨y,hy,hk.le⟩,by linarith [dist_triangle_left (q n x) (d k) y,pos n]⟩
  have ex (x : X) (n : ℕ) : ∃ y ∈ C x, dist y (q n x) ≤ r n := by
    induction n with
    | zero =>
      obtain ⟨y,hy⟩ := ne x
      obtain ⟨k,hk⟩ := (denseRange_denseSeq M).exists_dist_lt y (pos 0)
      exact request (p:=hit 0 x) ⟨k,y,hy,hk.le⟩
    | succ n ih => exact (go x n ih).1
  have lim (x) : ∃ y, Tendsto (fun n => q n x) atTop (nhds y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
      (fun n => (go x n (ex x n)).2))
  choose f hf using lim
  refine ⟨f,measurable_of_tendsto_metrizable mq (tendsto_pi_nhds.mpr hf),?_,?_⟩
  · intro x
    rw [← (closed x).closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have tr : Tendsto r atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n,h1,h2⟩ := ((tr.eventually (gt_mem_nhds (half_pos hε))).and
      (Metric.tendsto_nhds.mp (hf x) _ (half_pos hε))).exists
    obtain ⟨y,hy,hd⟩ := ex x n
    exact ⟨y,hy,by linarith [dist_triangle_left (f x) y (q n x),dist_comm (q n x) y]⟩
  · intro x y h
    exact tendsto_nhds_unique (hf x) ((hf y).congr (eq y x h.symm))

end Homogeneous
