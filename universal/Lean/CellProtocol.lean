module

public import ForestCounts

@[expose] public section

/-!
# A universal coding rule for all nodes of a Borel family

A parameter describes one cell, including its ordered child windows.
One and the same code is used at every occurrence of that parameter.
The full realization, a global index and the intensity are not supplied
to the code.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

variable {T E Z : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
  [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
  [MeasurableSpace Z] {η : Measure E} [SFinite η] [NullSingletonClass η]
  {A : T → Set E}

structure Protocol (η : Measure E) [SFinite η] [NullSingletonClass η] (A : T → Set E) (g : T × Config E → Z) where
  cells : Cells η A
  bdd : ∀ t, IsBounded (A t)
  test : Measurable g
  sampler : Code T E (fun t => normalized η (A t))
  recode : Record (readNode sampler g)

namespace Protocol
variable {g : T × Config E → Z} (p : Protocol η A g)

def make [StandardBorelSpace Z] (h : Cells η A) (ba : ∀ t, IsBounded (A t)) (mg : Measurable g) :
    Protocol η A g := ⟨h,ba,mg,h.code,(node_record h.code g mg).some⟩

def data (A : T → Set E) (g : T × Config E → Z) (t : T) (x : Config E) :=
  g (t,cut (A t) x)

def put (t : T) : Config E × ℝ → ℝ := output p.recode t (count (A t)) (data A g t)

def inverseData (t : T) (n : ℕ) (v : ℝ) : Z :=
  g (t,readLeaf p.sampler ((n,t),word v))

theorem put_meas : Measurable (uncurry p.put) := by
  have ma : MeasurableSet {q : (T × Config E × ℝ) × E | q.2 ∈ A q.1.1} :=
    p.cells.graph.preimage (measurable_fst.fst.prodMk measurable_snd)
  have mn := Config.variable_count measurable_snd.fst ma (fun q => p.bdd q.1)
  have mc := Config.variable_cut (A := fun q : T × Config E × ℝ => A q.1)
    measurable_snd.fst ma
  exact p.recode.mp.comp ((mn.prodMk measurable_fst).prodMk
    ((p.test.comp (measurable_fst.prodMk mc)).prodMk measurable_snd.snd))

theorem put_at (t : T) : Measurable (p.put t) :=
  p.put_meas.comp measurable_prodMk_left

section
omit [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]

omit [StandardBorelSpace E] in
theorem local_put (t : T) : Inside (A t) (p.put t) := by
  intro x y h u
  change p.recode.put ((count (A t) x,t),g (t,cut (A t) x),u) =
    p.recode.put ((count (A t) y,t),g (t,cut (A t) y),u)
  rw [h,count_eq_of_cut h]

theorem law (t : T) {r : ℝ≥0} {μ : Measure (Config E)} (P : Poisson η r μ) :
    (μ.prod unitLaw).map (fun z => (count (A t) z.1,p.put t z)) =
      (μ.map (count (A t))).prod unitLaw :=
  (poisson_record p.sampler g p.recode P (p.cells.cell t) (p.bdd t)
    (p.cells.pos t) (t := t) rfl p.test).1

theorem back (t : T) {r : ℝ≥0} {μ : Measure (Config E)} (P : Poisson η r μ) :
    ∀ᵐ z ∂μ.prod unitLaw,
      p.inverseData t (count (A t) z.1) (p.put t z) = data A g t z.1 ∧
      p.recode.seed ((count (A t) z.1,t),p.put t z) = z.2 :=
  (poisson_record p.sampler g p.recode P (p.cells.cell t) (p.bdd t)
    (p.cells.pos t) (t := t) rfl p.test).2

end

variable {I : Type*} {t : I → T} {k : I → ℕ} {r : ℝ≥0} {μ : Measure (Config E)}

/-- Sufficient conditions in terms of the data consumed by each node. -/
structure Layout (A : T → Set E) (g : T × Config E → Z) (t : I → T) (k : I → ℕ) : Prop where
  related : ∀ i j, j ≠ i → k i ≤ k j → Compatible (A (t i)) (A (t j))
  visible : ∀ i j, j ≠ i → k i ≤ k j → Blind (A (t i)) (data A g (t j))

theorem forest (P : Poisson η r μ) (h : Layout A g t k) :
    Forest μ (A ∘ t) k (p.put ∘ t) where
  sets i := p.cells.cell _
  bdd i := p.bdd _
  meas i := p.put_at _
  inside i := p.local_put _
  fresh i := p.law _ P
  order i j ne le u := by
    intro x y hn he
    have hn' := compatible_blind (p.bdd _) (h.related i j ne le) x y hn he
    have hd := h.visible i j ne le x y hn he
    change p.recode.put ((count (A (t j)) x,t j),data A g (t j) x,u) =
      p.recode.put ((count (A (t j)) y,t j),data A g (t j) y,u)
    rw [hn',hd]

theorem simultaneously [Countable I] (P : Poisson η r μ) (h : Layout A g t k) :
    let output := Forest.allRecords (p.put ∘ t)
    (μ.prod (Forest.seeds I)).map output = Forest.seeds I ∧
    ∀ᵐ z ∂μ.prod (Forest.seeds I), ∀ i,
      p.inverseData (t i) (count (A (t i)) z.1) (output z i) = data A g (t i) z.1 ∧
      p.recode.seed ((count (A (t i)) z.1,t i),output z i) = z.2 i := by
  have := P.prob
  refine ⟨(p.forest P h).iid P,?_⟩
  exact Forest.nodewise (p := fun i z =>
    p.inverseData (t i) (count (A (t i)) z.1) (p.put (t i) z) = data A g (t i) z.1 ∧
    p.recode.seed ((count (A (t i)) z.1,t i),p.put (t i) z) = z.2)
    (fun i => p.back (t i) P)

end Protocol
end UniversalPoisson.Tree
