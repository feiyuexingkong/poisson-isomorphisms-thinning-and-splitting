module

public import Forest

@[expose] public section

/-!
# Independence of all retained records from an ancestor total

Nested counting tests, restricted families of records and count-vector
observations are treated on the original product space.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

section
variable {E : Type*} [MetricSpace E] {A B : Set E}

/-- Either the whole tested interior enters the count, or none of it does. -/
def Compatible (A B : Set E) : Prop := A ⊆ B ∨ Disjoint A B

theorem count_eq_of_cut {x y : Config E} (h : cut A x = cut A y) :
    count A x = count A y := congrArg (fun z : Config E => z.pts.ncard) h

theorem subcut_eq {x y : Config E} (h : cut A x = cut A y) (sub : B ⊆ A) :
    cut B x = cut B y :=
  (cut_cut sub x).symm.trans ((congrArg (cut B) h).trans (cut_cut sub y))

theorem split_count (x : Config E) (bb : IsBounded B) (sub : A ⊆ B) :
    count B x = count A x + count (B \ A) x := by
  have h : x.pts ∩ B = x.pts ∩ A ∪ x.pts ∩ (B \ A) := by
    ext z
    simp only [mem_inter_iff,mem_union,mem_sdiff]
    grind
  have dis : Disjoint (x.pts ∩ A) (x.pts ∩ (B \ A)) :=
    disjoint_left.mpr fun _ a b => b.2.2 a.2
  unfold count
  rw [h,ncard_union_eq dis (x.locallyFinite _ (bb.subset sub))
    (x.locallyFinite _ (bb.subset sdiff_subset))]

omit [MetricSpace E] in
theorem outside_of_disjoint (hd : Disjoint A B) : B ⊆ Aᶜ :=
  fun _ hz h => disjoint_left.mp hd h hz

theorem compatible_blind (bb : IsBounded B) (h : Compatible A B) :
    Blind A (count B) := by
  intro x y n hxy
  rcases h with sub | dis
  · rw [split_count x bb sub,split_count y bb sub,n,
      count_eq_of_cut (subcut_eq hxy (sdiff_subset_compl B A))]
  · exact count_eq_of_cut (subcut_eq hxy (outside_of_disjoint dis))

end

namespace Forest
variable {I J E : Type*} [MetricSpace E] [MeasurableSpace E]
  {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)}
  {A : I → Set E} {F : I → Config E × ℝ → ℝ} {level : I → ℕ}

theorem subforest (a : Forest μ A level F) {e : J → I} (he : Injective e) :
    Forest μ (A ∘ e) (level ∘ e) (F ∘ e) where
  sets j := a.sets (e j)
  bdd j := a.bdd (e j)
  meas j := a.meas (e j)
  inside j := a.inside (e j)
  fresh j := a.fresh (e j)
  order i j h l := a.order (e i) (e j) (he.ne h) l

theorem seeds_projection {e : J → I} (he : Injective e) :
    MeasurePreserving (fun x : I → ℝ => x ∘ e) (seeds I) (seeds J) := by
  classical
  have m : Measurable (fun x : I → ℝ => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨m,Measure.eq_infinitePi _ ?_⟩
  intro s U mu
  let B := Function.extend e U (fun _ => Set.univ)
  have be (j : J) : B (e j) = U j := he.extend_apply U _ j
  have eq : (fun x : I → ℝ => x ∘ e) ⁻¹' Set.pi (s : Set J) U =
      Set.pi (↑(s.image e) : Set I) B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro h _ ⟨j,hj,rfl⟩
      rw [be]
      exact h j hj
    · intro h j hj
      rw [← be]
      exact h _ ⟨j,hj,rfl⟩
  have mb : ∀ i ∈ s.image e, MeasurableSet (B i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [be]
    exact mu j hj
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet mu),eq,
    seeds,Measure.infinitePi_pi _ mb,Finset.prod_image he.injOn]
  simp only [be]

theorem below_count (a : Forest μ A level F) (P : Poisson η r μ) {B : Set E}
    (mb : MeasurableSet B) (bb : IsBounded B) {e : J → I} (he : Injective e)
    (sub : ∀ j, A (e j) ⊆ B) :
    (μ.prod (seeds I)).map (fun p => (count B p.1,allRecords F p ∘ e)) =
      (μ.map (count B)).prod (seeds J) := by
  have := P.prob
  have h := a.subforest he
  have hpr := (MeasurePreserving.id μ).prod (seeds_projection he)
  have hh := h.independent P (P.mcount B mb bb)
    (fun j => compatible_blind bb (Or.inl (sub j)))
  refine Eq.trans ?_ hh
  have m : Measurable (fun p => (count B p.1,allRecords (F ∘ e) p)) :=
    ((P.mcount B mb bb).comp measurable_fst).prodMk h.allRecords_meas
  rw [← hpr.map_eq,Measure.map_map m hpr.measurable]
  rfl

/-- Countably many one-node inverse identities lift simultaneously to
the source configuration and its field of independent seeds. -/
theorem nodewise [Countable I] [IsProbabilityMeasure μ] {p : I → Config E × ℝ → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ.prod unitLaw, p i x) :
    ∀ᵐ z ∂μ.prod (seeds I), ∀ i, p i (z.1,z.2 i) := by
  apply ae_all_iff.mpr
  intro i
  have hm : MeasurePreserving (fun w : I → ℝ => w i) (seeds I) unitLaw :=
    measurePreserving_eval_infinitePi _ i
  have hpr := (MeasurePreserving.id μ).prod hm
  have hi := h i
  rw [← hpr.map_eq] at hi
  exact ae_of_ae_map hpr.measurable.aemeasurable hi

end Forest
end UniversalPoisson.Tree
