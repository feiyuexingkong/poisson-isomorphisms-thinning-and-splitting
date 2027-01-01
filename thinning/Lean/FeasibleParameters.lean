module

public import RuleCovers

@[expose] public section

/-!
# Universal measurability of Poisson thinning feasibility for each fixed source intensity
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

open Counts

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

theorem feasible_measurable (ν : Measure S) [IsProbabilityMeasure ν] (G : Set (S ≃ᵐ S))
    (a : ℝ) (μ : Measure ℝ) [SFinite μ] :
    NullMeasurableSet {b ∈ Ico 0 a | Feasible ν G (pois a) (pois b)} μ := by
  rcases le_or_gt a 0 with h|h
  · rw [Ico_eq_empty_of_le h]
    simp
  have p := process_probability ν (pois_law h.le)
  obtain ⟨𝒜,e,d⟩ := exists_countable_measureDense (process ν (pois a))
  let : Countable 𝒜 := e.to_subtype
  refine branch_hull (K := Stage 𝒜) (layer ν G a) measurableSet_Ico
      (fun _ x => x.1) ?_ ?_ (fun b hb _ g => ⟨hb,branch_limit h.le hb.1 g⟩)
  · rintro b ⟨hb,T,t,x⟩
    obtain ⟨v,q⟩ := approximate d 0 t.meas
    obtain ⟨w,r⟩ := approximate d 1 t.meas
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨w,hb,T,t,x,q,r⟩⟩
  · rintro n i j b ⟨hb,T,t,x,_,r⟩
    obtain ⟨w,q⟩ := approximate d (n+1+1) t.meas
    exact mem_iUnion.mpr ⟨w,hb,T,t,x,r,q⟩

end EquivariantThinning.Retention
