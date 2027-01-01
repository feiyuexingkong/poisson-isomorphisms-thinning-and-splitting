module

public import WeightedCut

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace EquivariantThinning
namespace Purify

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : Set (Ω → Ω)} {T : Set (Ω → ℝ)} {cost : Ω → ℝ}

variable {J : Type*} [Fintype J]
variable [IsProbabilityMeasure μ]

/-- A table of weights, with total weight at most one at each input. -/
structure Menu (G : Set (Ω → Ω)) (p : J → Ω → ℝ) : Prop where
  label : ∀ j, Label G (p j)
  mass : ∀ x, ∑ j, p j x ≤ 1

variable {p q r : J → Ω → ℝ}

/-- No new label is introduced, and every test sees the same mass. -/
structure Refines (μ : Measure Ω) (G : Set (Ω → Ω)) (T : Set (Ω → ℝ))
    (p q : J → Ω → ℝ) : Prop where
  menu : Menu G q
  sum : ∀ x, ∑ j, q j x = ∑ j, p j x
  law : ∀ j, Same μ T (q j) (p j)
  support : ∀ j x, p j x = 0 → q j x = 0

omit [IsProbabilityMeasure μ] in
lemma Refines.trans (a : Refines μ G T p q) (b : Refines μ G T q r) :
    Refines μ G T p r :=
  ⟨b.menu,fun x => (b.sum x).trans (a.sum x),
    fun j φ hφ => (b.law j φ hφ).trans (a.law j φ hφ),
    fun j x h => b.support j x (a.support j x h)⟩

/-- Process a single pair while leaving all other labels unchanged. -/
lemma pair_step (gain : LocalGain μ G T cost) (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) (hp : Menu G p)
    {i j : J} (hne : i ≠ j) :
    ∃ q, Refines μ G T p q ∧ ∀ x, q i x = 0 ∨ q j x = 0 := by
  classical
  have pair (x : Ω) : p i x + p j x ≤ 1 := by
    calc
      _ = ∑ k ∈ ({i,j} : Finset J), p k x := by simp [hne]
      _ ≤ ∑ k, p k x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => (hp.label k).nonneg x)
      _ ≤ 1 := hp.mass x
  obtain ⟨u,v,hu,hv,hs,gu,gv,zu,zv,c⟩ := separate_pair gain hc hi
    (hp.label i) (hp.label j) pair
  let q := fun k => if k = i then u else if k = j then v else p k
  have qi : q i = u := by simp [q]
  have qj : q j = v := by simp [q,hne.symm]
  have other (k) (ki : k ≠ i) (kj : k ≠ j) : q k = p k := by simp [q,ki,kj]
  have total (x : Ω) : ∑ k, q k x = ∑ k, p k x := by
    let D : Finset J := {i,j}
    have same : (∑ k ∈ D, q k x) = ∑ k ∈ D, p k x := by
      simpa [D, hne, qi, qj] using hs x
    have rest : (∑ k ∈ Dᶜ, q k x) = ∑ k ∈ Dᶜ, p k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have off : k ≠ i ∧ k ≠ j := by simpa [D] using hk
      rw [other k off.1 off.2]
    rw [← Finset.sum_add_sum_compl D (fun k => q k x),same,rest,
        Finset.sum_add_sum_compl]
  refine ⟨q,⟨⟨?_,fun x => (total x).trans_le (hp.mass x)⟩,total,?_,?_⟩,?_⟩
  · intro k
    by_cases ki : k = i
    · rw [ki,qi]; exact hu
    by_cases kj : k = j
    · rw [kj,qj]; exact hv
    rw [other k ki kj]
    exact hp.label k
  · intro k
    by_cases ki : k = i
    · rw [ki,qi]; exact gu
    by_cases kj : k = j
    · rw [kj,qj]; exact gv
    rw [other k ki kj]
    exact fun _ _ => rfl
  · intro k
    by_cases ki : k = i
    · rw [ki,qi]; exact zu
    by_cases kj : k = j
    · rw [kj,qj]; exact zv
    rw [other k ki kj]
    exact fun _ h => h
  · rw [qi,qj]
    exact c

/-- Previously separated pairs stay separated pointwise. -/
lemma eliminate (gain : LocalGain μ G T cost) (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) (hp : Menu G p) (s : Finset (J × J)) :
    ∃ q, Refines μ G T p q ∧
      ∀ a ∈ s, a.1 ≠ a.2 → ∀ x, q a.1 x = 0 ∨ q a.2 x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨p,⟨hp,fun _ => rfl,fun _ _ _ => rfl,fun _ _ h => h⟩,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q,hq,prev⟩ := ih
    by_cases ha : a.1 = a.2
    · refine ⟨q,hq,?_⟩
      intro b hb ne
      rcases Finset.mem_insert.mp hb with h|h
      · exact (ne (h.symm ▸ ha)).elim
      · exact prev b h ne
    obtain ⟨r,hr,done⟩ := pair_step gain hc hi hq.menu ha
    refine ⟨r,hq.trans hr,?_⟩
    intro b hb ne x
    rcases Finset.mem_insert.mp hb with h|h
    · subst b
      exact done x
    exact (prev b h ne x).imp (hr.support _ x) (hr.support _ x)

/-- Finite categorical purification. Every input in B has exactly one
allowed label. Tests are preserved separately for every label. -/
theorem partition (gain : LocalGain μ G T cost) (hc : Integrable cost μ)
    (hi : ∀ φ ∈ T, Integrable φ μ) (labels : ∀ j, Label G (p j))
    (B : Set Ω) (total : ∀ x, ∑ j, p j x = B.indicator (fun _ => (1:ℝ)) x) :
    ∃ D : J → Set Ω, (∀ j, MeasurableSet (D j)) ∧
      (∀ j, ∀ σ ∈ G, ∀ x, σ x ∈ D j ↔ x ∈ D j) ∧
      (∀ j, D j ⊆ B) ∧ (∀ x ∈ B, ∃! j, x ∈ D j) ∧
      (∀ j, ∀ x ∈ D j, 0 < p j x) ∧
      (∀ j, Same μ T ((D j).indicator (fun _ => (1:ℝ))) (p j)) := by
  classical
  have hp : Menu G p := by
    refine ⟨labels,?_⟩
    intro x
    rw [total]
    by_cases hx : x ∈ B <;> simp [hx]
  obtain ⟨q,hq,sep⟩ := eliminate gain hc hi hp Finset.univ
  let D : J → Set Ω := fun j => {x | 0 < q j x}
  have sl (j x) (h : x ∈ D j) :
      q j x = B.indicator (fun _ => (1:ℝ)) x := by
    have a : 0 < q j x := h
    rw [← total,← hq.sum,Finset.sum_eq_single j]
    · intro k _ kn
      exact (sep (k,j) (Finset.mem_univ _) kn x).resolve_right a.ne'
    · simp
  have sub (j : J) : D j ⊆ B := by
    intro x hx
    by_contra hn
    have gt : 0 < q j x := hx
    rw [sl j x hx,indicator_of_notMem hn] at gt
    exact lt_irrefl _ gt
  have zero (j x) (h : x ∉ D j) : q j x = 0 :=
    le_antisymm (le_of_not_gt h) ((hq.menu.label j).nonneg x)
  refine ⟨D,fun j => measurableSet_lt measurable_const (hq.menu.label j).meas,
    ?_,sub,?_,?_,?_⟩
  · intro j σ hσ x
    simp only [D,mem_ofPred_eq,(hq.menu.label j).stable σ hσ]
  · intro x hx
    have ex : ∃ j, x ∈ D j := by
      by_contra none
      have all (j : J) : q j x = 0 := zero j x (fun h => none ⟨j,h⟩)
      have s := (hq.sum x).trans (total x)
      simp [hx,all] at s
    obtain ⟨j,hj⟩ := ex
    refine ⟨j,hj,?_⟩
    intro k hk
    have a : 0 < q j x := hj
    have b : 0 < q k x := hk
    by_contra ne
    exact b.ne' ((sep (k,j) (Finset.mem_univ _) ne x).resolve_right a.ne')
  · intro j x hx
    have gt : 0 < q j x := hx
    exact lt_of_le_of_ne (labels j |>.nonneg x)
       (fun h => gt.ne' (hq.support j x h.symm))
  · intro j
    have id : (D j).indicator (fun _ => (1:ℝ)) = q j := by
      funext x
      by_cases hx : x ∈ D j
      · rw [sl j x hx,indicator_of_mem hx,indicator_of_mem (sub j hx)]
      · rw [indicator_of_notMem hx,zero _ _ hx]
    rw [id]
    exact hq.law j

end Purify
end EquivariantThinning
