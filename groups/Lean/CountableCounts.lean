module

public import Configurations

@[expose] public section

/-!
# Recovering count measurability from the avoidance sigma-field

Counting at least n+2 points is a countable union over basic open
sets meeting the configuration whose complement contains at least n+1
further points. This proof needs no probability law.
-/

open Set Metric Bornology TopologicalSpace
noncomputable section
namespace UniversalPoisson.Config

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {A : Set E}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem count_more (n : ℕ) (ba : IsBounded A) :
    count A ⁻¹' Ioi (n+1) =
      ⋃ U ∈ countableBasis E,
        (miss (A ∩ U))ᶜ ∩ (count (A \ U) ⁻¹' Ioi n) := by
  ext x
  simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_inter_iff,mem_compl_iff,
    in_miss, ne_empty_iff_nonempty, count]
  have hf := x.locallyFinite A ba
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (ncard_pos hf).mp (by omega)
    have hop : IsOpen ((x.pts ∩ A) \ {z})ᶜ := hf.sdiff.isClosed.isOpen_compl
    obtain ⟨U,hu,hzu,hs⟩ :=
      (isBasis_countableBasis E).mem_nhds_iff.mp (hop.mem_nhds (x := z) (by simp))
    refine ⟨U,hu,⟨z,hz.1,hz.2,hzu⟩,?_⟩
    have he : x.pts ∩ (A \ U) = (x.pts ∩ A) \ {z} := by
      ext y
      simp only [mem_inter_iff,mem_sdiff,mem_singleton_iff]
      exact ⟨fun ⟨hy,ha,hn⟩ => ⟨⟨hy,ha⟩,fun ey => hn (ey ▸ hzu)⟩,
        fun ⟨⟨hy,ha⟩,hn⟩ => ⟨hy,ha,fun hu => hs hu ⟨⟨hy,ha⟩,hn⟩⟩⟩
    rw [he,ncard_sdiff_singleton_of_mem hz]
    omega
  · rintro ⟨U,_,⟨z,hz,ha,hu⟩,hc⟩
    have hs : x.pts ∩ (A \ U) ⊂ x.pts ∩ A :=
      ⟨fun _ hy => ⟨hy.1,hy.2.1⟩,fun he => (he ⟨hz,ha⟩).2.2 hu⟩
    have := ncard_lt_ncard hs hf
    omega

theorem measurable_count (ha : MeasurableSet A) (ba : IsBounded A) :
    Measurable (count A) := by
  apply measurable_of_Ioi
  intro n
  induction n generalizing A with
  | zero =>
    have hz : count A ⁻¹' Ioi 0 = (miss A)ᶜ := by
      ext x
      simp only [mem_preimage,mem_Ioi,mem_compl_iff,in_miss_iff x ba,Nat.pos_iff_ne_zero]
    rw [hz]
    exact (measurable_miss ha ba).compl
  | succ n ih =>
    rw [count_more n ba]
    apply MeasurableSet.biUnion (countable_countableBasis E)
    intro U hu
    have hm := (isOpen_of_mem_countableBasis hu).measurableSet
    exact (measurable_miss (ha.inter hm) (ba.subset inter_subset_left)).compl.inter
      (ih (ha.diff hm) (ba.subset sdiff_subset))

end UniversalPoisson.Config
