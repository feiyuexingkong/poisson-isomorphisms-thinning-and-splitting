module

public import PrefixAllocation

@[expose] public section

/-!
# Passing a count down an ancestral path

The kth edge maps the count at k+1 to the count at k. The height
chosen for each trial is a Borel function of the volume sequence.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace UniversalPoisson.Tree

def cascade (b : Rain.Table) : Rain.Table
  | 0 => id
  | n+1 => cascade b n ∘ b n

theorem cascade_actual {b : Rain.Table} {N : ℕ → ℕ}
    (h : ∀ k, b k (N (k+1)) = N k) (k : ℕ) :
    cascade b k (N k) = N 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cascade,comp_apply,h,ih]

theorem cascade_mono {b : Rain.Table} (h : ∀ k, Monotone (b k)) (k : ℕ) :
    Monotone (cascade b k) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih => exact ih.comp (h k)

theorem nat_select {S : Type*} [MeasurableSpace S] :
    Measurable (fun z : (ℕ → S) × ℕ => z.1 z.2) :=
  measurable_from_prod_countable_left fun n => measurable_pi_apply n

theorem cascade_meas : Measurable cascade := by
  refine Measurable.of_eval fun k => ?_
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine Measurable.of_eval fun n => ?_
    exact nat_select.comp
      (ih.prodMk ((measurable_pi_apply n).comp (measurable_pi_apply k)))

namespace CellsData
open Codes Config

variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {a : ℕ → I} {j : ℕ → ℕ}

structure Path (d : CellsData η A) (t : I → T) (a : ℕ → I) (j : ℕ → ℕ) : Prop where
  branch : ∀ k, t (a (k+1)) ∉ d.leaves
  edge : ∀ k, d.slots (t (a (k+1))) (j k) = A (t (a k))
  grows : Tendsto (fun k => η.real (A (t (a k)))) atTop atTop

def steps (t : I → T) (a : ℕ → I) (j : ℕ → ℕ) (w : I → ℝ) : Rain.Table :=
  fun k => d.descend (t (a (k+1))) (j k) (w (a (k+1)))

set_option maxHeartbeats 500000 in
omit [SFinite η] [NullSingletonClass η] in
theorem steps_meas : Measurable (d.steps t a j) := by
  unfold steps
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_pi_iff.mpr
  intro n
  have m : Measurable (fun w : I → ℝ => (t (a (k+1)),j k,w (a (k+1)),n)) :=
    measurable_const.prodMk (measurable_const.prodMk
      ((measurable_pi_apply (a (k+1))).prodMk measurable_const))
  exact d.descend_meas.comp (f := fun w : I → ℝ => (t (a (k+1)),j k,w (a (k+1)),n)) m

omit [Nonempty E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem cascade_seed :
    ∀ᵐ w ∂Forest.seeds I, ∀ k, Monotone (cascade (d.steps t a j w) k) := by
  have hs (k : ℕ) : ∀ᵐ w ∂Forest.seeds I, Monotone (d.steps t a j w k) := by
    have mp : MeasurePreserving (fun w : I → ℝ => w (a (k+1))) (Forest.seeds I) unitLaw :=
      measurePreserving_eval_infinitePi _ _
    filter_upwards [mp.quasiMeasurePreserving.ae (d.descend_mono (t (a (k+1))))] with w hw
    exact hw (j k)
  exact (ae_all_iff.mpr hs).mono fun _ h => cascade_mono h

theorem cascade_out [Countable I] {l : I → ℕ} {r : ℝ≥0} {μ : Measure (Config E)}
    (P : Poisson η r μ) (h : d.Nested t l) (p : d.Path t a j) :
    let out := Forest.allRecords (d.protocol.put ∘ t)
    ∀ᵐ z ∂μ.prod (Forest.seeds I), ∀ k,
      cascade (d.steps t a j (out z)) k (count (A (t (a k))) z.1) =
        count (A (t (a 0))) z.1 := by
  filter_upwards [(d.records P h).2] with z hz
  apply cascade_actual (N := fun k => count (A (t (a k))) z.1)
  intro k
  have he := d.descend_exact (p.branch k) (hz (a (k+1))).1 (j k)
  rw [p.edge] at he
  exact he

end CellsData
end UniversalPoisson.Tree
