module

public import ProductStep

@[expose] public section

/-! # Almost sure site identities for the common product map -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

variable [IsProbabilityMeasure ν]

theorem with_packet {P : ℝ≥0 → Measure (Process d)} (p : Laws P)
    (Q : Poisson volume b ν) :
    ∃ Ψ : Process d → Process d × Process d, Measurable Ψ ∧
      ∀ r, 0 < r → IsoAt (P r) ((P r).prod ν) Ψ ∧
        ∀ᵐ x ∂P r, ProductStep ν x (Ψ x).1 (Ψ x).2 := by
  obtain ⟨U,m,h⟩ := (observation d).same_unpack Q atSite_meas
  let s := euclideanSlots d
  let Φ := adjoin s.display s.restore U
  have f : Measurable Φ := by
    have a := m.comp s.display_meas
    exact (s.restore_meas.comp (a.fst.prodMk a.snd.snd)).prodMk a.snd.fst
  refine ⟨Φ,f,fun r hr => ?_⟩
  have A := p r hr
  have := A.prob
  let baseLaw := (P r).map data
  have prob : IsProbabilityMeasure baseLaw :=
    by
    constructor
    unfold baseLaw data
    rw [Measure.map_apply (realized d).describe_meas MeasurableSet.univ,
      preimage_univ,measure_univ]
  have z := public_partition A hr Q
  obtain ⟨u,v⟩ := h baseLaw prob z
  have I := site_decomposition A hr
  have q := adjoin_iso I (s.restore_iso A (plentiful A hr)) u
  refine ⟨q,?_⟩
  have ret : IsoAt (baseLaw.prod (ν.prod (seeds ℕ))) (law (P r)) (pack ν) :=
    (observation d).random_pack Q atSite_meas z
  have back := ret.back_again m v
  have um := u.mp.comp I.mp
  have good := um.quasiMeasurePreserving.ae (mixed_good A hr Q)
  have proj := (public_projection (ν := ν) baseLaw).comp um
  have undoGood := proj.quasiMeasurePreserving.ae (read_undo A hr)
  have valid := (measurePreserving_fst.comp q.mp).quasiMeasurePreserving.ae
    (s.ae_valid A (plentiful A hr))
  filter_upwards [rich A hr,valid,I.mp.quasiMeasurePreserving.ae back,
    undoGood,good] with x hx ha hb he hg
  exact packet (v := U (read x)) hx ha hb.symm he hg.1 hg.2

end UniversalPoisson.Local
