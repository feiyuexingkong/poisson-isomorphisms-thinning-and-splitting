module

public import ThinningIff

@[expose] public section

/-!
# Comparing symmetry constraints to unrestricted thinning
-/
open MeasureTheory Filter Set IIDCloud
noncomputable section
namespace EquivariantThinning
open Counts

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {p q : Counts.Seq}

/-- No symmetry constraints are imposed when G is empty. -/
def Feasible (ν : Measure S) (G : Set (S ≃ᵐ S)) (p q : Counts.Seq) :=
  ∃ T, Thinning G T ∧ (process ν p).map T = process ν q

omit [IsProbabilityMeasure ν] in
lemma feasible_mono {H : Set (S ≃ᵐ S)} (sub : H ⊆ G) (h : Feasible ν G p q) :
    Feasible ν H p q := by
  obtain ⟨T,ht,e⟩ := h
  exact ⟨T,⟨ht.meas,ht.sub,fun g hg => ht.equiv g (sub hg)⟩,e⟩

/-- Pointwise interchangeability forces complete obstruction. -/
theorem tau_of_swap (ν : Measure S) [IsProbabilityMeasure ν]
    (hs : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y ∧ g y = x) :
    tau ν G = 1 := by
  obtain ⟨D,h⟩ := maximal_exists ν G
  have he : D = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hx
    have ne : x ≠ y := fun e => h.1.2.2 x y hx (by simpa only [e] using hx)
    obtain ⟨g,hg,a,b⟩ := hs x y ne
    have hy := (h.1.2.1 g hg x y).mpr hx
    rw [a,b] at hy
    exact h.1.2.2 x y hx hy
  rw [tau_maximal h,he]
  simp [covered,Measure.real]

variable [StandardBorelSpace S] [NullSingletonClass ν]

omit [IsProbabilityMeasure ν] in
lemma unrestricted_statistic (ν : Measure S) [NullSingletonClass ν] :
    PairStatistic ν ∅ := by
  let f := embeddingReal S
  have m : Measurable f := measurable_embeddingReal S
  refine ⟨fun p => f p.1 + f p.2,(m.comp measurable_fst).add (m.comp measurable_snd),
    ?_,fun _ _ => add_comm _ _,fun _ h => h.elim⟩
  filter_upwards with x
  intro t
  have h : {y | f x + f y = t}.Subsingleton := by
    intro y hy z hz
    exact (measurableEmbedding_embeddingReal S).injective
      (add_left_cancel ((show f x + f y = t from hy).trans (Eq.symm hz)))
  simpa only [ae_iff,not_not] using h.measure_zero ν

theorem tau_unrestricted (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    tau ν ∅ = 0 := by
  let f := embeddingReal S
  let D := {p : S × S | f p.1 < f p.2}
  have m : Measurable f := measurable_embeddingReal S
  have h : Admissible ∅ D :=
    ⟨measurableSet_lt (m.comp measurable_fst) (m.comp measurable_snd),fun _ hg => hg.elim,
      fun x y a b => (show f x < f y from a).not_ge (show f y < f x from b).le⟩
  have ne : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    simp [ae_iff]
  have eq : covered D =ᵐ[ν.prod ν] univ := by
    filter_upwards [ne] with p hp
    exact iff_of_true (lt_or_gt_of_ne ((measurableEmbedding_embeddingReal S).injective.ne hp))
      (mem_univ p)
  have bound := covered_bound ν h
  rw [measureReal_congr eq,show (ν.prod ν).real univ = 1 by simp [Measure.real]] at bound
  linarith [(tau_unit ν ∅).1]

theorem unrestricted_iff (hp : Law p) (hq : Law q) :
    Feasible ν ∅ p q ↔ Criterion p q 0 := by
  rw [Feasible,thinning_iff (ν := ν) (G := ∅) (fun _ hg => hg.elim)
      (unrestricted_statistic ν) hp hq,
    tau_unrestricted]

theorem equivariant_iff_unrestricted (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hp : Law p) (hq : Law q) :
    Feasible ν G p q ↔ Feasible ν ∅ p q ∧
      p 0 + excess p q 1 + tau ν G * excess p q 2 ≤ q 0 := by
  constructor
  · intro h
    exact ⟨feasible_mono (Set.empty_subset _) h,((thinning_iff hG hd hp hq).mp h).empty⟩
  · rintro ⟨h,b⟩
    exact thinning_sufficient hG hd hp hq ⟨((unrestricted_iff hp hq).mp h).counts,b⟩

theorem all_laws_of_tau_zero (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (ht : tau ν G = 0) (hp : Law p) (hq : Law q) :
    Feasible ν G p q ↔ Feasible ν ∅ p q := by
  rw [unrestricted_iff hp hq,Feasible,thinning_iff hG hd hp hq,ht]

end EquivariantThinning
