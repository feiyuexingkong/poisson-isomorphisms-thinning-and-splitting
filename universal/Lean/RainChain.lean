module

public import TreeIncrement

@[expose] public section

/-! # The one-step Poisson extension determines all finite-dimensional distributions -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

abbrev Rate := {r : ℝ≥0 // 0 < r}

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

abbrev History (E : Type*) [MetricSpace E] := Rate → Config E

def past (D : Rate → Ω → Config E) (S : Finset Rate) (x : Ω) : History E :=
  fun i => if i ∈ S then D i x else ofCloud ∅

def extend (r b : Rate) (z : History E × Config E) : History E :=
  fun i => if i = b then Config.join (z.1 r,z.2) else z.1 i

theorem past_meas {D : Rate → Ω → Config E} (m : ∀ i, Measurable (D i)) (S : Finset Rate) :
    Measurable (past D S) :=
  Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _) (m i) measurable_const

theorem extend_meas (r b : Rate) : Measurable (extend (E := E) r b) :=
  Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _)
    (measurable_join.comp (((measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd))
    ((measurable_pi_apply i).comp measurable_fst)

omit [MeasurableSpace E] [MeasurableSpace Ω] in
theorem extended {D : Rate → Ω → Config E} {S : Finset Rate} {r b : Rate}
    (m : r ∈ S) {x y : Ω} {z : Config E} (e : ∀ i ∈ S, D i x = D i y)
    (a : D b x = Config.join (D r y,z)) :
    past D (insert b S) x = extend r b (past D S y,z) := by
  funext i
  by_cases h : i = b
  · subst i
    simp only [past,extend,Finset.mem_insert_self,ite_eq_left m,ite_true,a]
  · by_cases f : i ∈ S
    · simp [past,extend,h,f,e i f]
    · simp [past,extend,h,f]

structure Chain (P : ℝ≥0 → Measure (Config E)) (μ : Measure Ω)
    (D : Rate → Ω → Config E) : Prop where
  single : ∀ i, MeasurePreserving (D i) μ (P i.val)
  next : ∀ (S : Finset Rate) (r b : Rate), r ∈ S → (∀ i ∈ S, i ≤ r) → r < b →
    μ.map (past D (insert b S)) =
      ((μ.map (past D S)).prod (P (b.val-r.val))).map (extend r b)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem past_empty (D : Rate → Ω → Config E) :
    past D ∅ = fun _ _ => ofCloud ∅ := by
  funext x i
  simp [past]

def once (b : Rate) (x : Config E) : History E :=
  fun i => if i = b then x else ofCloud ∅

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem past_once (D : Rate → Ω → Config E) (b : Rate) :
    past D (insert b ∅) = once b ∘ D b := by
  funext x i
  by_cases h : i = b
  · subst i
    simp [once,past]
  · simp [once,past,h]

theorem Chain.finite {P : ℝ≥0 → Measure (Config E)} {D : Rate → Ω → Config E}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {C : Rate → Ω' → Config E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Chain P μ D) (g : Chain P ν C) (S : Finset Rate) :
    μ.map (past D S) = ν.map (past C S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [past_empty,Measure.map_const,measure_univ,one_smul]
  | insert b S hb ih =>
    by_cases h : S.Nonempty
    · have m := S.max'_mem h
      have l := fun i hi => S.le_max' i hi
      rw [f.next S _ b m l (hb _ m),g.next S _ b m l (hb _ m),ih]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      have m : Measurable (once (E := E) b) :=
        Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _) measurable_id measurable_const
      rw [past_once D,past_once C,← Measure.map_map m (f.single b).measurable,
        ← Measure.map_map m (g.single b).measurable,(f.single b).map_eq,(g.single b).map_eq]

end UniversalPoisson.Rain
