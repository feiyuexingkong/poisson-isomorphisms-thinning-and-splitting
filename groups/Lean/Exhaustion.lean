module

public import BlockGeometry

@[expose] public section

/-!
# Exhaustions by compact open subgroups

In the remaining case the initial volume can be arbitrarily large.
At every level the chain contains a prescribed term of a compact
covering and has a prescribed lower bound on volume.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal

noncomputable section
namespace PoissonGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [WeaklyLocallyCompactSpace G] [NoncompactSpace G] [SigmaCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem remaining_exhaustion (η : Measure G) [η.IsHaarMeasure] (h : Remaining G) (r : ℝ) :
    ∃ H : ℕ → Block G, Monotone (fun n => ((H n).H : Set G)) ∧
      (⋃ n, ((H n).H : Set G)) = univ ∧
      r ≤ η.real (H 0).H ∧ Tendsto (fun n => η.real (H n).H) atTop atTop := by
  obtain ⟨H,op,cp,hv⟩ := large_block η h r
  have grow (n : ℕ) (B : Block G) :
      ∃ D : Block G, (B.H : Set G) ⊆ D.H ∧ compactCovering G n ⊆ D.H ∧
        (n:ℝ) + 1 ≤ η.real D.H := by
    obtain ⟨K,_,kc,kv⟩ := large_block η h ((n:ℝ)+1)
    obtain ⟨L,lo,lc,sub⟩ := compact_subset_block h
      (B.cp.union ((isCompact_compactCovering G n).union kc))
    refine ⟨⟨L,lo,lc⟩,subset_union_left.trans sub,?_,kv.trans ?_⟩
    · exact subset_union_left.trans (subset_union_right.trans sub)
    · exact measureReal_mono (subset_union_right.trans (subset_union_right.trans sub))
        lc.measure_lt_top.ne
  choose f hf using grow
  let D : ℕ → Block G := Nat.rec ⟨H,op,cp⟩ f
  refine ⟨D,monotone_nat_of_le_succ (fun n => (hf n (D n)).1),?_,hv,?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n,hn⟩ := exists_mem_compactCovering z
    exact mem_iUnion.mpr ⟨n+1,(hf n (D n)).2.1 hn⟩
  · refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    cases n with
    | zero => rw [Nat.cast_zero]; exact measureReal_nonneg
    | succ n =>
      rw [Nat.cast_succ]
      exact (hf n (D n)).2.2

end PoissonGroups
