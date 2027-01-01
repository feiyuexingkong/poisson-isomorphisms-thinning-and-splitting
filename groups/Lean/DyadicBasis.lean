module

public import TranslationFrames

@[expose] public section

/-!
# A two-sided dyadic basis of symmetric compact neighborhoods
-/

open Set Function Filter TopologicalSpace
open scoped Pointwise Topology

noncomputable section
namespace Homogeneous
namespace Struble

variable {G : Type*} [Group G]


variable [TopologicalSpace G]

structure Disk (G : Type*) [Group G] [TopologicalSpace G] where
  carrier : Set G
  near : carrier ∈ 𝓝 (1:G)
  finite : IsCompact carrier
  symm : ∀ x ∈ carrier, x⁻¹ ∈ carrier

lemma Disk.one (D : Disk G) : 1 ∈ D.carrier := mem_of_mem_nhds D.near

structure Basis (G : Type*) [Group G] [TopologicalSpace G] where
  disks : ℤ → Disk G
  triple : ∀ n, (disks n).carrier * (disks n).carrier * (disks n).carrier ⊆
    (disks (n+1)).carrier
  exhaust : ∀ x : G, ∃ n, x ∈ (disks n).carrier
  shrink : ∀ A ∈ 𝓝 (1:G), ∃ n, (disks n).carrier ⊆ A

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

omit [SecondCountableTopology G] in
theorem little {A : Set G} (h : A ∈ 𝓝 (1:G)) :
    ∃ D : Disk G, D.carrier ⊆ A := by
  obtain ⟨K,⟨k,c⟩,hK⟩ := (compact_basis_nhds _).mem_iff.mp h
  refine ⟨⟨K ∩ K⁻¹,inter_mem k (inv_mem_nhds_one _ k),c.inter c.inv,?_⟩,
    inter_subset_left.trans hK⟩
  intro x hx
  exact ⟨hx.2,by simp [hx.1]⟩

omit [SecondCountableTopology G] in
theorem tighter (D : Disk G) {A : Set G} (a : A ∈ 𝓝 (1:G)) :
    ∃ C : Disk G, C.carrier ⊆ A ∧ C.carrier * C.carrier * C.carrier ⊆ D.carrier := by
  obtain ⟨U,ou,hu,su⟩ := exists_open_nhds_one_mul_subset D.near
  obtain ⟨V,ov,hv,sv⟩ := exists_open_nhds_one_mul_subset (ou.mem_nhds hu)
  obtain ⟨C,hC⟩ := little (inter_mem a (ov.mem_nhds hv))
  have t : C.carrier ⊆ V := hC.trans inter_subset_right
  exact ⟨C,hC.trans inter_subset_left,
    (Set.mul_subset_mul ((Set.mul_subset_mul t t).trans sv)
      (t.trans ((Set.subset_mul_left _ hv).trans sv))).trans su⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
theorem bigger (D : Disk G) {A : Set G} (a : IsCompact A) :
    ∃ C : Disk G, A ⊆ C.carrier ∧ D.carrier * D.carrier * D.carrier ⊆ C.carrier := by
  let V := D.carrier ∪ (A ∪ D.carrier * D.carrier * D.carrier)
  have v : IsCompact V := D.finite.union
    (a.union ((D.finite.mul D.finite).mul D.finite))
  refine ⟨⟨V ∪ V⁻¹,mem_of_superset D.near (subset_union_left.trans subset_union_left),
    v.union v.inv,?_⟩,?_,?_⟩
  · intro x hx
    rcases hx with h|h
    · exact Or.inr (by simp [h])
    exact Or.inl h
  · exact subset_union_left.trans (subset_union_right.trans subset_union_left)
  exact subset_union_right.trans (subset_union_right.trans subset_union_left)

theorem basis_exists (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    Nonempty (Basis G) := by
  obtain ⟨D,_⟩ := little (G := G) univ_mem
  obtain ⟨s,hs⟩ := Filter.exists_antitone_basis (𝓝 (1:G))
  choose f hf using fun n C => tighter C (hs.mem n)
  choose g hg using fun n C => bigger C (isCompact_compactCovering G n)
  let small : ℕ → Disk G := Nat.rec D f
  let large : ℕ → Disk G := Nat.rec D g
  let P : ℤ → Disk G := fun i => match i with
    | .ofNat n => large n
    | .negSucc n => small (n+1)
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro n
    cases n with
    | ofNat k => exact (hg k (large k)).2
    | negSucc k =>
      cases k with
      | zero => exact (hf 0 D).2
      | succ j => exact (hf (j+1) (small (j+1))).2
  · intro x
    obtain ⟨n,h⟩ := exists_mem_compactCovering x
    exact ⟨Int.ofNat (n+1),(hg n (large n)).1 h⟩
  intro A a
  obtain ⟨n,_,sub⟩ := hs.toHasBasis.mem_iff.mp a
  exact ⟨Int.negSucc n,((hf n (small n)).1).trans sub⟩

end Struble
end Homogeneous
