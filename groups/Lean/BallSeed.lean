module

public import SeedFieldLaw
public import BlockGeometry
public import PoissonCounts

@[expose] public section

/-!
# A shared uniform seed for the two marginal constructions
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]


structure Source (E : Type*) [MeasurableSpace E] where
  V : Set (Cloud E)
  seed : Cloud E → ℝ
  test : MeasurableSet V
  measurable : Measurable seed

def useful (v : Sight E 2) := 2 < v.2.1 ∧ 0 < v.1.card ∧ v.1.card < v.2.1

lemma useful_meas : MeasurableSet {v : Sight E 2 | useful v} :=
  (measurableSet_lt measurable_const measurable_snd.fst).inter
    ((measurableSet_lt measurable_const (measurable_card.comp measurable_fst)).inter
      (measurableSet_lt (measurable_card.comp measurable_fst) measurable_snd.fst))

variable [StandardBorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
   [NullSingletonClass ν] {f g : Cloud E → Cloud E} {a b : ℝ}

structure SideLaw (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (v a : ℝ) (u : Source E) (f : Cloud E → Cloud E) : Prop where
  meas : Measurable f
  sub : ∀ c, f c ⊆ c
  mp : (process ν v).map f = process ν a
  data : ∃ R, Detail ν ∅ 2 f R ∧
    (∀ c, c ∈ u.V ↔ useful (R c).1) ∧ ∀ c ∈ u.V, (R c).2.1 = u.seed c

def plainCode (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (n : ℕ) : OrderCode ν ∅ n where
  value := embeddingReal (Tuple E n)
  meas := measurable_embeddingReal _
  stable _ h := h.elim
  diffuse := by
    intro i
    filter_upwards with x
    intro t
    by_cases ht : ∃ w : Tuple E n, embeddingReal _ w = t
    · obtain ⟨w,rfl⟩ := ht
      filter_upwards [avoid_value ν i (w i)] with y hy
      intro he
      have eq := congrFun ((measurableEmbedding_embeddingReal _).injective he) i
      rw [fresh_eq] at eq
      exact hy eq
    exact ae_of_all _ fun y he => ht ⟨_,he⟩
  distinct := by
    filter_upwards [ae_injective ν n] with x hx
    intro π σ e
    exact Equiv.ext fun i => hx
      (congrFun ((measurableEmbedding_embeddingReal _).injective e) i)

omit [MeasurableSpace E] [StandardBorelSpace E] in
lemma sizes {x y z : Cloud E} (h : Allocated x y z) : y.card + z.card = x.card := by
  classical
  have dis : Disjoint y.pts z.pts := Finset.disjoint_left.mpr fun w => (h w).2
  have e : x.pts = y.pts ∪ z.pts := Finset.ext fun w => (h w).1.trans Finset.mem_union.symm
  unfold Cloud.card
  rw [e,Finset.card_union_of_disjoint dis]

def splitEvent (f g : Cloud E → Cloud E) :=
  {c : Cloud E | 0 < (f c).card ∧ 0 < (g c).card}

omit [StandardBorelSpace E] in
lemma splitEvent_meas (mf : Measurable f) (mg : Measurable g) :
    MeasurableSet (splitEvent f g) :=
  (measurableSet_lt measurable_const (measurable_card.comp mf)).inter
    (measurableSet_lt measurable_const (measurable_card.comp mg))

omit [StandardBorelSpace E] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma event_useful (s : BlockSplit ν ∅ a b 2 f g) (c : Cloud E) :
    (c ∈ splitEvent f g ↔ 2 < c.card ∧ 0 < (f c).card ∧ (f c).card < c.card) ∧
    (c ∈ splitEvent f g ↔ 2 < c.card ∧ 0 < (g c).card ∧ (g c).card < c.card) := by
  have sum := sizes (s.part c)
  have small (h : c.card ≤ 2) : (f c).card = c.card := congrArg _ (s.small c h)
  simp only [splitEvent,mem_ofPred_eq]
  by_cases h : c.card ≤ 2
  · have := small h
    omega
  omega

lemma empty_bound (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (ha : 9 ≤ a) : (process ν a).real (Cloud.card ⁻¹' {0}) < 1/2 := by
  rw [measureReal_def,process_card,expTerm_zero,mul_one,ENNReal.toReal_ofReal
    (Real.exp_pos _).le,Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp a]

end Homogeneous
