module

public import Detailed
public import RandomRain

@[expose] public section

/-! # All intermediate sources are projections of one Poisson process independent of geometry -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {P : ℝ≥0 → Measure (Process d)}

abbrev Shower (d : ℕ) := Config (Space d × ℝ)

structure Coupling (P : ℝ≥0 → Measure (Process d)) (ν : Measure (Process d))
    (A : AbsMap d) (Z : Process d → Shower d) : Prop where
  measurable : Measurable Z
  poisson : Poisson (Rain.base volume) 1 (ν.map Z)
  independent : MeasurePreserving (fun y => (chart y,Z y)) ν ((ν.map chart).prod (ν.map Z))
  recovers : ∀ r : Rain.Rate, ∀ᵐ z ∂(P r.val).prod ν, Rain.projection r (Z (A z)) = z.1

theorem chart_iso (Q : Poisson volume b ν) (hb : 0 < b) :
    IsoAt ν ((law ν).prod (seeds Idx)) entry := by
  have := Q.prob
  have pr : IsProbabilityMeasure (ν.map data) := base_probability (realized d).describe_meas
  exact (openMarks_iso (ν.map data) ℕ).comp (site_decomposition Q hb)

theorem coupling (p : Laws P) (Q : Poisson volume b ν) (hb : 0 < b)
    {t : CodeTable d} {A : AbsMap d} (m : Measurable t)
    (H : ∀ᵐ w ∂law ν, ∃ l : nodes w → ℕ, (Levels.cells d).Hierarchy (t w ∘ Subtype.val) l)
    (a : ∀ r, 0 < r → ∀ᵐ z ∂(P r).prod ν, Recorded t z.1 z.2 (A z)) :
    ∃ Z, Coupling P ν A Z := by
  have := Q.prob
  have pr : IsProbabilityMeasure (ν.map data) := base_probability (realized d).describe_meas
  obtain ⟨ρ,q⟩ := Rain.reference (η := volume) (0 : Space d)
  have := q.prob
  obtain ⟨Z,f,k⟩ := (Levels.cells d).rain (P := P) p nodes_meas m H q
  have u := f.comp (chart_iso Q hb).mp
  have l : MeasurePreserving (Z ∘ entry) ν ρ := measurePreserving_snd.comp u
  have w : MeasurePreserving chart ν (law ν) := measurePreserving_fst.comp (chart_iso Q hb).mp
  refine ⟨Z ∘ entry,l.measurable,?_,?_,?_⟩
  · rwa [l.map_eq]
  · rw [w.map_eq,l.map_eq]
    exact u
  · intro r
    have := (p _ r.property).prob
    filter_upwards [(before (μ := P r.val) Q hb).mp.quasiMeasurePreserving.ae (k r),
      a r.val r.property] with z he hz
    have eq : entry (A z) = (chart z.2,record t (chart z.2,z.1,noise z.2)) :=
      Prod.ext hz.geometry hz.letters
    rw [comp_apply,eq]
    exact he

theorem rain (p : Laws P) (Q : Poisson volume b ν) (hb : 0 < b) [IsProbabilityMeasure ν] :
    ∃ (t : CodeTable d) (Ψ : ProductMap d) (A : AbsMap d) (Z : Process d → Shower d),
      Coupling P ν A Z ∧ (∀ r, 0 < r → Detailed (P r) ν t Ψ A) := by
  obtain ⟨Ψ,_,h⟩ := with_packet p Q
  obtain ⟨t,A,m,H,_,v⟩ := assembled_record p Q hb
  obtain ⟨Z,z⟩ := coupling p Q hb m H (fun r hr => (v r hr).2)
  refine ⟨t,Ψ,A,Z,z,fun r hr => ?_⟩
  exact ⟨⟨(h r hr).1,(v r hr).1,(h r hr).2,(v r hr).2.mono
    fun _ l => l.toAbsStep⟩,(v r hr).2⟩

end UniversalPoisson.Local
