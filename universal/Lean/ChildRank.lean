module

public import SiteTree

@[expose] public section

/-! # Locally ordering the children by their heights -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

variable {w : State d} {k i j : ℕ}

def labelKey (w : State d) (i : ℕ) : ℝ ×ₗ ℕ := toLex (w.2 i,i)

def prior (w : State d) (k i : ℕ) :=
  {j | j ∈ active w k ∧ parent w k j = parent w k i ∧ labelKey w j < labelKey w i}

def rank (w : State d) (k i : ℕ) := (prior w k i).ncard

theorem Regular.prior_finite (g : Regular w) (k i : ℕ) : (prior w k i).Finite :=
  (g.children k (parent w k i)).subset fun _ h => h.2.1

theorem Regular.rank_lt (g : Regular w) (a : i ∈ active w k)
    (p : parent w k i = parent w k j) (l : labelKey w i < labelKey w j) :
    rank w k i < rank w k j := by
  refine ncard_lt_ncard ⟨fun _ h => ⟨h.1,h.2.1.trans p,h.2.2.trans l⟩,?_⟩
    (g.prior_finite _ _)
  intro h
  exact lt_irrefl _ (h (show i ∈ prior w k j from ⟨a,p,l⟩)).2.2

theorem Regular.rank_unique (g : Regular w) (a : i ∈ active w k) (b : j ∈ active w k)
    (p : parent w k i = parent w k j) (e : rank w k i = rank w k j) : i = j := by
  rcases lt_trichotomy (labelKey w i) (labelKey w j) with l|l|l
  · exact ((g.rank_lt a p l).ne e).elim
  · exact congrArg (fun q : ℝ ×ₗ ℕ => (ofLex q).2) l
  exact ((g.rank_lt b p.symm l).ne e.symm).elim

theorem parent_meas (k i : ℕ) : Measurable (fun w : State d => parent w k i) :=
  (owner_meas (k+1)).comp (measurable_id.prodMk
    (pt_meas.comp (measurable_id.prodMk measurable_const)))

theorem prior_meas (k i j : ℕ) : MeasurableSet {w : State d | j ∈ prior w k i} := by
  have h (l : ℕ) : Measurable (fun w : State d => w.2 l) :=
    (measurable_pi_apply l).comp measurable_snd
  have e : MeasurableSet {w : State d | labelKey w j < labelKey w i} := by
    simp only [labelKey,Prod.Lex.lt_iff,ofLex_toLex]
    exact (measurableSet_lt (h j) (h i)).union
      ((measurableSet_eq_fun (h j) (h i)).inter (MeasurableSet.const _))
  exact (active_meas j k).inter
    ((measurableSet_eq_fun (parent_meas k j) (parent_meas k i)).inter e)

theorem rank_meas {Ω : Type*} [MeasurableSpace Ω] {v : Ω → State d}
    (m : Measurable v) (g : ∀ p, Regular (v p)) (k i : ℕ) :
    Measurable (fun p => rank (v p) k i) := by
  classical
  let F (p : Ω) := ((g p).prior_finite k i).toFinset
  have mf : Measurable F := by
    apply measurable_to_countable'
    intro s
    have e : F ⁻¹' {s} = ⋂ j, {p | (j ∈ prior (v p) k i) ↔ j ∈ s} := by
      ext p
      rw [mem_preimage,mem_singleton_iff,Finset.ext_iff,mem_iInter]
      simp only [F,Set.Finite.mem_toFinset,mem_ofPred_eq]
    rw [e]
    apply MeasurableSet.iInter
    intro j
    have a := (prior_meas k i j).preimage m
    by_cases h : j ∈ s
    · simp only [h,iff_true]
      exact a
    simp only [h,iff_false]
    exact a.compl
  have e : (fun p => rank (v p) k i) = Finset.card ∘ F := by
    funext p
    exact ncard_eq_toFinset_card _ ((g p).prior_finite k i)
  rw [e]
  exact (measurable_of_countable _).comp mf

end UniversalPoisson.Levels
