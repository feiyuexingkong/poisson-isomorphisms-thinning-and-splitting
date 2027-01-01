module

public import MovingWindow
public import WindowCode

@[expose] public section

/-!
# A common record for all bounded cells of a Borel family

The rate is not an argument to the encoder. Leaf and branch data use
the very same construction, with no exception at zero counts or a
one-child branch.
-/
open MeasureTheory Set Function Metric Bornology ProbabilityTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson

variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    [Nonempty E]

open Config
theorem Config.variable_count {f : T → Config E} (mf : Measurable f)
    {A : T → Set E} (ma : MeasurableSet {p : T × E | p.2 ∈ A p.1})
    (ba : ∀ t, IsBounded (A t)) : Measurable (fun t => count (A t) (f t)) := by
  let o := Classical.ofNonempty (α := E)
  let V (n : ℕ) := closedBall o (n:ℝ)
  apply measurable_of_Ioi
  intro k
  have eq : (fun t => count (A t) (f t)) ⁻¹' Ioi k =
      ⋃ n, (fun t => count (V n) (cut (A t) (f t))) ⁻¹' Ioi k := by
    ext t
    simp only [mem_preimage,mem_Ioi,mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := sub_ball o (ba t)
      have he : (cut (A t) (f t)).pts ∩ V n = (f t).pts ∩ A t :=
        inter_eq_self_of_subset_left (inter_subset_right.trans hn)
      exact ⟨n,by unfold count; rw [he]; exact h⟩
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le hn (ncard_le_ncard inter_subset_left ((f t).locallyFinite _ (ba t)))
  rw [eq]
  exact MeasurableSet.iUnion fun n =>
    ((Config.measurable_count (A := V n) measurableSet_closedBall isBounded_closedBall).comp
      (variable_cut mf ma)) measurableSet_Ioi

namespace Codes
variable {η : Measure E} [SFinite η] [NullSingletonClass η]
    {A : T → Set E} (h : Cells η A) (ba : ∀ t, IsBounded (A t))

include ba in
theorem leaf_records :
    ∃ (put : T × Config E × ℝ → ℝ) (seed : (ℕ × T) × ℝ → ℝ),
    Measurable put ∧ Measurable seed ∧
    ∀ (t : T) (r : ℝ≥0) (μ : Measure (Config E)), Poisson η r μ →
    let N := count (A t)
    (μ.prod unitLaw).map (fun p => (N p.1,put (t,p))) =
      (μ.map N).prod unitLaw ∧
    ∀ᵐ p ∂μ.prod unitLaw, readLeaf h.code ((N p.1,t),word (put (t,p))) =
      cut (A t) p.1 ∧ seed ((N p.1,t),put (t,p)) = p.2 := by
  let g : T × Config E → Config E := Prod.snd
  have mg : Measurable g := measurable_snd
  obtain ⟨b⟩ := node_record h.code g mg
  let U := fun z : T × Config E × ℝ =>
    b.put ((count (A z.1) z.2.1,z.1),cut (A z.1) z.2.1,z.2.2)
  have ma : MeasurableSet {p : (T × Config E × ℝ) × E | p.2 ∈ A p.1.1} :=
    h.graph.preimage (measurable_fst.fst.prodMk measurable_snd)
  have mn := Config.variable_count measurable_snd.fst ma (fun p => ba p.1)
  have mc := Config.variable_cut (A := fun p : T × Config E × ℝ => A p.1)
    measurable_snd.fst ma
  refine ⟨U,b.seed,b.mp.comp ((mn.prodMk measurable_fst).prodMk
    (mc.prodMk measurable_snd.snd)),b.ms,?_⟩
  intro t r μ P
  exact poisson_record h.code g b P (h.cell t) (ba t) (h.pos t) (t := t) rfl mg

include ba in
/-- Any countable family of subwindows can be stored; a partition is not
needed for this single-node conclusion. The forward procedure sees only
the parent count, the child counts, and a fresh seed. -/
theorem branch_records {I : Type} [Countable I] (B : T → I → Set E)
    (mb : ∀ i, MeasurableSet {p : T × E | p.2 ∈ B p.1 i})
    (sub : ∀ t i, B t i ⊆ A t) :
    ∃ (put : (ℕ × T) × (I → ℕ) × ℝ → ℝ) (seed : (ℕ × T) × ℝ → ℝ),
    Measurable put ∧ Measurable seed ∧
    ∀ (t : T) (r : ℝ≥0) (μ : Measure (Config E)), Poisson η r μ →
    let N := count (A t)
    let out := fun p : Config E × ℝ => put ((N p.1,t),(fun i => count (B t i) p.1),p.2)
    (μ.prod unitLaw).map (fun p => (N p.1,out p)) =
      (μ.map N).prod unitLaw ∧
    ∀ᵐ p ∂μ.prod unitLaw,
      (∀ i, count (B t i) (readLeaf h.code ((N p.1,t),word (out p))) =
        count (B t i) p.1) ∧ seed ((N p.1,t),out p) = p.2 := by
  let g : T × Config E → I → ℕ := fun z i => count (B z.1 i) z.2
  have mg : Measurable g := by
    apply Measurable.of_eval
    intro i
    exact Config.variable_count (A := fun z : T × Config E => B z.1 i) measurable_snd
      ((mb i).preimage (measurable_fst.fst.prodMk measurable_snd))
      (fun p => (ba p.1).subset (sub p.1 i))
  obtain ⟨b⟩ := node_record h.code g mg
  refine ⟨b.put,b.seed,b.mp,b.ms,?_⟩
  intro t r μ P
  have hr := poisson_record h.code g b P (h.cell t) (ba t) (h.pos t) (t := t) rfl mg
  have e : (fun x => g (t,cut (A t) x)) = (fun x i => count (B t i) x) := by
    funext x i
    exact cut_count (sub t i) x
  dsimp only at hr
  rw [e] at hr
  refine ⟨hr.1,?_⟩
  filter_upwards [hr.2] with p hp
  exact ⟨fun i => (congrFun hp.1 i).trans (cut_count (sub t i) p.1),hp.2⟩

end Codes
end UniversalPoisson
